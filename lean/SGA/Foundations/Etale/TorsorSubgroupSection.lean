/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapTorsor
import SGA.Foundations.Etale.InverseImageTorsor

/-!
# Sections of a torsor, and a larger group

Let `F ⟶ H` be an injective map of sheaves of groups, `P` a torsor under `F`, `Q` one under `H`, and `P ⟶ Q` an equivariant map.

* `Torsor.nonempty_of_isQuotient`: suppose that `Q` has a section over `K`, and that all sections of `H/F` over `K` come from `H`. Then
  `P` has a section over `K`.
* `SectionMap.nonempty_section_of_homOver`: let `F` and `H` be the inverse images of sheaves `G` and `N` along `m : T' ⟶ T`. It is enough
  that the sections over `K` of the inverse image of every sheaf of sets on `T` come from sections near a geometric point of `T`.
-/

universe w v u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {F H : Cᵒᵖ ⥤ GrpCat.{w}} {φ : F ⟶ H}
  (hφ : ∀ U, Function.Injective (φ.app U)) (hH : Presieve.IsSheaf J (H ⋙ CategoryTheory.forget GrpCat))
  {A : Sheaf J (Type w)} {π : (trivial J H hH).obj ⟶ A.obj} (HA : IsQuotient φ (trivial J H hH) A π)
  {P : Torsor J F} {Q : Torsor J H} (ι : HomOver φ P Q)

include hφ HA ι in
/-- Let `P ⟶ Q` be an equivariant map of torsors, over an injective map of groups `F ⟶ H`. If `Q` has a section over `K` and all sections
of `H/F` over `K` come from `H`, then `P` has a section over `K`. -/
theorem nonempty_of_isQuotient {K : C} (q : Q.obj.obj (op K))
    (hK : ∀ a : A.obj.obj (op K), ∃ h : H.obj (op K), π.app (op K) (show (trivial J H hH).obj.obj (op K) from h) = a) :
    Nonempty (P.obj.obj (op K)) := by
  have hA := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  let z {V : C} (f : V ⟶ K) (p : P.obj.obj (op V)) : A.obj.obj (op V) :=
    π.app (op V) (show (trivial J H hH).obj.obj (op V) from Q.diff (Q.obj.map f.op q) (ι.hom.app _ p))
  have hmk {V : C} (h : H.obj (op V)) (f : F.obj (op V)) :
      π.app (op V) (show (trivial J H hH).obj.obj (op V) from φ.app _ f * h) =
        π.app (op V) (show (trivial J H hH).obj.obj (op V) from h) :=
    ((HA.app_eq_iff (show (trivial J H hH).obj.obj (op V) from h) _).2 ⟨f, rfl⟩).symm
  have hz {V : C} (f : V ⟶ K) (p p' : P.obj.obj (op V)) : z f p = z f p' := by
    obtain ⟨g, rfl⟩ := (P.existsUnique_smul' p p').exists
    simp only [z]
    rw [ι.map_smul, Q.diff_smul_right, hmk]
  have hzm {V V' : C} (f : V ⟶ K) (p : P.obj.obj (op V)) (b : V' ⟶ V) :
      A.obj.map b.op (z f p) = z (b ≫ f) (P.obj.map b.op p) := by
    simp only [z]
    rw [← NatTrans.naturality_apply]
    refine congrArg (π.app (op V')) ?_
    change H.map b.op (Q.diff _ _) = _
    rw [Q.map_diff, op_comp, Functor.map_comp_apply, NatTrans.naturality_apply]
  let a : Presieve.FamilyOfElements A.obj (P.nonemptySieve K).arrows := fun V f hf ↦ z f (Classical.choice hf)
  have ha : a.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    simp only [a]
    rw [hzm, hzm, ← e]
    exact hz _ _ _
  obtain ⟨s, hs, -⟩ := hA _ (P.nonemptySieve_mem K) a ha
  obtain ⟨h, rfl⟩ := hK s
  -- the sections of `P` which go to `h • q`
  have key {V : C} (f : V ⟶ K) (hf : P.nonemptySieve K f) :
      ∃ p : P.obj.obj (op V), ι.hom.app _ p = H.map f.op h • Q.obj.map f.op q := by
    let p := Classical.choice hf
    have h₁ : π.app (op V) (show (trivial J H hH).obj.obj (op V) from Q.diff (Q.obj.map f.op q) (ι.hom.app _ p)) =
        π.app (op V) (show (trivial J H hH).obj.obj (op V) from H.map f.op h) := by
      refine (hs f hf).symm.trans ?_
      exact (NatTrans.naturality_apply π f.op (show (trivial J H hH).obj.obj (op K) from h)).symm
    obtain ⟨g, hg⟩ := (HA.app_eq_iff _ _).1 h₁
    have hg' : φ.app _ g * Q.diff (Q.obj.map f.op q) (ι.hom.app _ p) = H.map f.op h := hg
    refine ⟨g • p, ?_⟩
    rw [ι.map_smul, ← hg', SemigroupAction.mul_smul, Q.diff_smul]
  choose p hp using @key
  have hinj {V : C} {x y : P.obj.obj (op V)} (hxy : ι.hom.app _ x = ι.hom.app _ y) : x = y := by
    obtain ⟨g, rfl⟩ := (P.existsUnique_smul' x y).exists
    rw [ι.map_smul] at hxy
    have h₁ : φ.app _ g = φ.app _ 1 := by
      rw [map_one]
      exact Q.eq_one_of_smul_eq hxy.symm
    rw [hφ _ h₁, _root_.one_smul]
  let b : Presieve.FamilyOfElements P.obj (P.nonemptySieve K).arrows := fun V f hf ↦ p f hf
  have hb : b.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    refine hinj ?_
    simp only [b]
    have h₃ {Y : C} (g : Z ⟶ Y) (f : Y ⟶ K) (hf : P.nonemptySieve K f) :
        ι.hom.app _ (P.obj.map g.op (p f hf)) = H.map (g ≫ f).op h • Q.obj.map (g ≫ f).op q := by
      rw [NatTrans.naturality_apply, hp, Q.map_smul', op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    rw [h₃, h₃, e]
  exact ⟨(P.isSheaf _ (P.nonemptySieve_mem K) b hb).exists.choose⟩

end CategoryTheory.Torsor

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}} {m : T' ⟶ T}

variable (m) in
/-- The sections over `K` of the inverse images of sheaves of sets on `T` come from sections near one point of `T`: each such section
comes from a section over some `W`, and each covering of `W` has a member through which `K ⟶ W` factors. -/
def Etale.IsStrictlyLocalOver (K : T'.Etale) : Prop :=
  ∀ (A : Sheaf T.smallEtaleTopology (Type u)) (x : ((etalePullback m).obj A).obj.obj (op K)),
    ∃ (W : T.Etale) (k : K ⟶ (Etale.pullback m).obj W) (a : A.obj.obj (op W)),
      ((etalePullback m).obj A).obj.map k.op (etaleUnitApp m A W a) = x ∧
      ∀ R ∈ T.smallEtaleTopology W, ∃ (W' : T.Etale) (b : W' ⟶ W) (k' : K ⟶ (Etale.pullback m).obj W'),
        R b ∧ k' ≫ (Etale.pullback m).map b = k

/-- Let `G ⟶ N` be an injective map of sheaves of groups on `T`, and `F ⟶ H` its inverse image on `T'`. Let `P ⟶ Q` be an equivariant map
from a torsor under `F` to a torsor under `H`. If `Q` has a section over `K` and `K` is strictly local over `T`, then `P` has a section
over `K`. -/
theorem SectionMap.nonempty_section_of_homOver {G N : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {F H : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hN : Presieve.IsSheaf T.smallEtaleTopology (N ⋙ CategoryTheory.forget GrpCat))
    (hF : Presieve.IsSheaf T'.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))
    (hH : Presieve.IsSheaf T'.smallEtaleTopology (H ⋙ CategoryTheory.forget GrpCat)) {φ : G ⟶ N}
    (hφ : ∀ U, Function.Injective (φ.app U)) {φ' : F ⟶ H} (hφ' : ∀ U, Function.Injective (φ'.app U))
    {Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (F ⋙ CategoryTheory.forget GrpCat)} (HΦ : Φ.IsInverseImage)
    (hΦ : Φ.IsGroupMap) {Ψ : SectionMap m (N ⋙ CategoryTheory.forget GrpCat) (H ⋙ CategoryTheory.forget GrpCat)}
    (HΨ : Ψ.IsInverseImage) (hΨ : Ψ.IsGroupMap)
    (hc : ∀ (W : T.Etale) (g : G.obj (op W)), φ'.app _ (hΦ.hom W g) = hΨ.hom W (φ.app _ g))
    {P : Torsor T'.smallEtaleTopology F} {Q : Torsor T'.smallEtaleTopology H} (ι : Torsor.HomOver φ' P Q) {K : T'.Etale}
    (hK : Etale.IsStrictlyLocalOver m K) (q : Q.obj.obj (op K)) : Nonempty (P.obj.obj (op K)) := by
  obtain ⟨A, π, HA⟩ := (Torsor.trivial T.smallEtaleTopology N hN).exists_isQuotient hφ hG
  let π₀ : (Torsor.trivial T.smallEtaleTopology N hN).toSheaf ⟶ A := ObjectProperty.homMk π
  let θ (W : T.Etale) : (Torsor.trivial T.smallEtaleTopology N hN).obj.obj (op W) →
      (Torsor.trivial T'.smallEtaleTopology H hH).obj.obj (op ((Etale.pullback m).obj W)) := fun x ↦ hΨ.hom W x
  have Hθ : IsInverseImageMap m (Torsor.trivial T.smallEtaleTopology N hN).toSheaf.obj
      (Torsor.trivial T'.smallEtaleTopology H hH).toSheaf.obj θ := HΨ.isInverseImageMap_hom hΨ
  have HA' := Torsor.IsQuotient.inverseImage (α := hΨ.hom) (β := hΦ.hom) (HΦ.isInverseImageMap_hom hΦ) hφ' hF hc (θ := θ) Hθ
    (fun W g x ↦ map_mul (hΨ.hom W) g x) (π := π₀) HA
  refine Torsor.nonempty_of_isQuotient hφ' hH HA' ι q fun a ↦ ?_
  obtain ⟨W, k, a₀, rfl, hW⟩ := hK A a
  obtain ⟨R, hR, hRa⟩ := HA.exists_local a₀
  obtain ⟨W', b, k', hb, rfl⟩ := hW R hR
  obtain ⟨x, hx⟩ := hRa b hb
  refine ⟨H.map k'.op (hΨ.hom W' x), ?_⟩
  refine (NatTrans.naturality_apply (Hθ.lift π₀).hom k'.op (θ W' x)).trans ?_
  have h₁ : (Hθ.lift π₀).hom.app _ (θ W' x) = etaleUnitApp m A W' (A.obj.map b.op a₀) :=
    (Hθ.lift_app π₀ W' x).trans (congrArg (etaleUnitApp m A W') hx)
  rw [h₁, ← (isInverseImageMap_unit m A).naturality, ← Functor.map_comp_apply, ← op_comp]

end AlgebraicGeometry.Scheme
