/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsStrictlyHenselian
import SGA.SGA1.ExposeXIII.TameHomSheaf
import SGA.SGA1.ExposeXIII.TameBaseChangeGroupsIso
import SGA.SGA1.ExposeXIII.TamePrimeToPProper

/-!
# SGA 1, Exposé XIII, 2.4 1), case a): `Hom(P, Q)` for tame torsors

Let `F` be the inverse image on `U` of a constructible sheaf of groups on `S`, and `P`, `Q` two tame torsors under `F`.

* `nonempty_etalePullback_homSheaf_iso`: a section of an inverse image of `P` identifies the inverse images of `Hom(P, Q)` and of `Q`.
* `restrictsBijectively_of_kummer`: a sheaf of sets on `Ū`, which comes from `S` on a Kummer covering of `Ū`, has the same sections on `Ū` and
  on `Ū'`.
* `restrictsBijectively_homSheaf_fromBase`: `Hom(P, Q)` has the same sections on `Ū` and on `Ū'`.
* `isCohomologicallyProperLEZero_homSheaf_fromBase`: `Hom(P, Q)` is cohomologically proper in dimension `≤ 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleUnitApp IsConstructibleSheaf RestrictsBijectively
  isInverseImageMap_unit IsInverseImageMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section HomSheaf

variable {T T' : Scheme.{u}} (c : T' ⟶ T) {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} (P Q : Torsor T.smallEtaleTopology G)

/-- The evaluation map `Hom(P, Q) × P ⟶ Q`, for sheaves of pairs. -/
noncomputable def evalPairHom : pairSheaf (Torsor.homSheaf P Q) P.toSheaf ⟶ Q.toSheaf :=
  ObjectProperty.homMk (P := Presheaf.IsSheaf _)
    { app := fun U ↦ ↾fun x : (Torsor.homSheaf P Q).obj.obj U × P.obj.obj U ↦ Torsor.homEvalAt (Torsor.homSheafEquiv P Q U.unop x.1) x.2
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun (x : (Torsor.homSheaf P Q).obj.obj U × P.obj.obj U) ↦
        NatTrans.naturality_apply (Torsor.evalHomSheaf (P := P) (Q := Q)).hom f x }

lemma evalPairHom_app (W : T.Etale) (φ : (Torsor.homSheaf P Q).obj.obj (op W)) (p : P.obj.obj (op W)) :
    (evalPairHom P Q).hom.app (op W) ((φ, p) : (Torsor.homSheaf P Q).obj.obj (op W) × P.obj.obj (op W)) =
      Torsor.homEvalAt (Torsor.homSheafEquiv P Q W φ) p := rfl

/-- A global section of the inverse image of `P` identifies the inverse images of `Hom(P, Q)` and of `Q`. -/
theorem nonempty_etalePullback_homSheaf_iso (x : ∀ U, ((etalePullback c).obj P.toSheaf).obj.obj U)
    (hx : ∀ ⦃U V : T'.Etaleᵒᵖ⦄ (f : U ⟶ V), ((etalePullback c).obj P.toSheaf).obj.map f (x U) = x V) :
    Nonempty ((etalePullback c).obj (Torsor.homSheaf P Q) ≅ (etalePullback c).obj Q.toSheaf) := by
  let H := Torsor.homSheaf P Q
  have HH := isInverseImageMap_unit c H
  have HP := isInverseImageMap_unit c P.toSheaf
  have HQ := isInverseImageMap_unit c Q.toSheaf
  have Hpair : IsInverseImageMap c (pairSheaf H P.toSheaf).obj (pairSheaf ((etalePullback c).obj H) ((etalePullback c).obj P.toSheaf)).obj _ :=
    HH.pair HP
  let ε := Hpair.lift (evalPairHom P Q)
  let τ : (etalePullback c).obj H ⟶ (etalePullback c).obj Q.toSheaf := ObjectProperty.homMk (P := Presheaf.IsSheaf _)
    { app := fun U ↦ ↾fun z ↦ ε.hom.app U ((z, x U) : ((etalePullback c).obj H).obj.obj U × ((etalePullback c).obj P.toSheaf).obj.obj U)
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Eq.trans ?_ (NatTrans.naturality_apply ε.hom f
          ((z, x U) : ((etalePullback c).obj H).obj.obj U × ((etalePullback c).obj P.toSheaf).obj.obj U))
        exact congrArg (fun r ↦ ε.hom.app V ((((etalePullback c).obj H).obj.map f z, r) :
          ((etalePullback c).obj H).obj.obj V × ((etalePullback c).obj P.toSheaf).obj.obj V)) (hx f).symm }
  -- the value of the map
  have hτ {V : T'.Etale} {W : T.Etale} (k : V ⟶ (Scheme.Etale.pullback c).obj W) (φ : H.obj.obj (op W)) (p : P.obj.obj (op W))
      (hp : x (op V) = ((etalePullback c).obj P.toSheaf).obj.map k.op (etaleUnitApp c P.toSheaf W p)) :
      τ.hom.app (op V) (((etalePullback c).obj H).obj.map k.op (etaleUnitApp c H W φ)) =
        ((etalePullback c).obj Q.toSheaf).obj.map k.op (etaleUnitApp c Q.toSheaf W (Torsor.homEvalAt (Torsor.homSheafEquiv P Q W φ) p)) := by
    have h₁ := Hpair.lift_app (evalPairHom P Q) W ((φ, p) : H.obj.obj (op W) × P.obj.obj (op W))
    change ε.hom.app (op V) ((((etalePullback c).obj H).obj.map k.op (etaleUnitApp c H W φ), x (op V)) :
      ((etalePullback c).obj H).obj.obj (op V) × ((etalePullback c).obj P.toSheaf).obj.obj (op V)) = _
    rw [hp]
    refine (NatTrans.naturality_apply ε.hom k.op ((etaleUnitApp c H W φ, etaleUnitApp c P.toSheaf W p) :
      ((etalePullback c).obj H).obj.obj (op ((Scheme.Etale.pullback c).obj W)) ×
        ((etalePullback c).obj P.toSheaf).obj.obj (op ((Scheme.Etale.pullback c).obj W)))).trans ?_
    exact congrArg (((etalePullback c).obj Q.toSheaf).obj.map k.op) h₁
  have hinj : Presheaf.IsLocallyInjective T'.smallEtaleTopology τ.hom := by
    refine ⟨fun {U} z z' hzz ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V, a, W, k, (φ : H.obj.obj (op W)), (φ' : H.obj.obj (op W)), ⟨v, rfl⟩, hφ, hφ'⟩ := HH.exists_common HH z z' u
    obtain ⟨V₁, a₁, W₁, k₁, (φ₁ : H.obj.obj (op W₁) × H.obj.obj (op W₁)), (p : P.obj.obj (op W₁)), ⟨v₁, rfl⟩, hφ₁, hp⟩ :=
      (HH.pair HH).exists_common HP ((((etalePullback c).obj H).obj.map a.op z, ((etalePullback c).obj H).obj.map a.op z') :
        ((etalePullback c).obj H).obj.obj (op V) × ((etalePullback c).obj H).obj.obj (op V)) (x (op V)) v
    have e₁ : ((etalePullback c).obj H).obj.map a₁.op (((etalePullback c).obj H).obj.map a.op z) =
      ((etalePullback c).obj H).obj.map k₁.op (etaleUnitApp c H W₁ φ₁.1) := congrArg _root_.Prod.fst hφ₁
    have e₂ : ((etalePullback c).obj H).obj.map a₁.op (((etalePullback c).obj H).obj.map a.op z') =
      ((etalePullback c).obj H).obj.map k₁.op (etaleUnitApp c H W₁ φ₁.2) := congrArg _root_.Prod.snd hφ₁
    rw [hx] at hp
    have e₃ := hτ k₁ φ₁.1 p hp
    have e₄ := hτ k₁ φ₁.2 p hp
    have e₅ : τ.hom.app (op V₁) (((etalePullback c).obj H).obj.map k₁.op (etaleUnitApp c H W₁ φ₁.1)) =
        τ.hom.app (op V₁) (((etalePullback c).obj H).obj.map k₁.op (etaleUnitApp c H W₁ φ₁.2)) := by
      rw [← e₁, ← e₂, NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ (congrArg _ hzz)
    rw [e₃, e₄] at e₅
    obtain ⟨W₂, b, w₂, hw₂, hb⟩ := HQ.eq_local W₁ _ _ V₁ k₁ e₅ v₁
    have hφφ : H.obj.map b.op φ₁.1 = H.obj.map b.op φ₁.2 := by
      apply (Torsor.homSheafEquiv P Q W₂).injective
      refine Torsor.over_hom_ext (P.obj.map b.op p) ?_
      have h₁ := NatTrans.naturality_apply (evalPairHom P Q).hom b.op ((φ₁.1, p) : H.obj.obj (op W₁) × P.obj.obj (op W₁))
      have h₂ := NatTrans.naturality_apply (evalPairHom P Q).hom b.op ((φ₁.2, p) : H.obj.obj (op W₁) × P.obj.obj (op W₁))
      exact h₁.trans (hb.trans h₂.symm)
    obtain ⟨V₂, a₂, l, ⟨v₂, rfl⟩, hl⟩ := Scheme.exists_etale_lift_of_left_eq k₁ b v₁ w₂ hw₂
    refine ⟨V₂, (a₂ ≫ a₁) ≫ a, v₂, ?_, ?_⟩
    · change ((etalePullback c).obj H).obj.map ((a₂ ≫ a₁) ≫ a).op z = ((etalePullback c).obj H).obj.map ((a₂ ≫ a₁) ≫ a).op z'
      simp only [op_comp, Functor.map_comp_apply]
      rw [e₁, e₂, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← hl, op_comp, Functor.map_comp_apply,
        Functor.map_comp_apply, HH.naturality, HH.naturality, hφφ]
    · change ((a₂.left ≫ a₁.left) ≫ a.left) v₂ = _
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  have hsurj : Presheaf.IsLocallySurjective T'.smallEtaleTopology τ.hom := by
    refine ⟨fun {U} q ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V, a, W, k, (q₀ : Q.obj.obj (op W)), (p : P.obj.obj (op W)), ⟨v, rfl⟩, hq, hp⟩ := HQ.exists_common HP q (x (op U)) u
    rw [hx] at hp
    refine ⟨V, a, v, ⟨((etalePullback c).obj H).obj.map k.op (etaleUnitApp c H W ((Torsor.homSheafEquiv P Q W).symm
      (Torsor.homOfSections p q₀))), ?_⟩, rfl⟩
    refine (hτ k _ p hp).trans (Eq.trans ?_ hq.symm)
    rw [Equiv.apply_symm_apply, Torsor.homEvalAt_homOfSections]
  have : IsIso τ := (Sheaf.isLocallyBijective_iff_isIso τ).1 ⟨hinj, hsurj⟩
  exact ⟨asIso τ⟩

/-- A global section of the inverse image of a torsor identifies it with the inverse image of the group. -/
theorem nonempty_etalePullback_torsor_iso (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ forget GrpCat))
    (y : ∀ U, ((etalePullback c).obj Q.toSheaf).obj.obj U)
    (hy : ∀ ⦃U V : T'.Etaleᵒᵖ⦄ (f : U ⟶ V), ((etalePullback c).obj Q.toSheaf).obj.map f (y U) = y V) :
    Nonempty ((etalePullback c).obj Q.toSheaf ≅ (etalePullback c).obj (groupSheaf hG)) := by
  let Q' := etalePullbackTorsor c hG Q
  let y' (U : T'.Etaleᵒᵖ) : Q'.obj.obj U := y U
  refine ⟨(Torsor.sheafIsoOfEquiv (A := (etalePullback c).obj (groupSheaf hG)) (B := (etalePullback c).obj Q.toSheaf) (fun U ↦
    Equiv.ofBijective (fun g : (Scheme.etalePullbackGroup c hG).obj (op U) ↦ (g • y' (op U) : Q'.obj.obj (op U)))
      ⟨Q'.smul_left_injective (y' (op U)), fun z ↦ (Q'.existsUnique_smul' (y' (op U)) z).exists⟩) fun U V f g ↦ ?_).symm⟩
  have h₁ := Q'.map_smul' f.op (show (Scheme.etalePullbackGroup c hG).obj (op U) from g) (y' (op U))
  have h₂ : Q'.obj.map f.op (y' (op U)) = y' (op V) := hy f.op
  rw [h₂] at h₁
  exact h₁.symm

end HomSheaf

section Kummer

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {g : X' ⟶ X} {t : S' ⟶ S} {p : X ⟶ S} {p' : X' ⟶ S'}
  (w : g ≫ p = p' ≫ t) (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f)) (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include w hf hf' hξ in
omit [IsAlgClosed Ω] in
/-- Let `G` be a sheaf of sets on `S`, and `B` a sheaf of sets on `Ū` whose inverse image on a Kummer covering of `Ū` is that of `G`. The
sections of `B` on `Ū` and of its inverse image on `Ū'` are the same. -/
theorem restrictsBijectively_of_kummer [IsSepClosed Ω] {n : ℕ} (hn : IsUnit (n : (ξ' ≫ g).strictLocalization))
    {G : Sheaf S.smallEtaleTopology (Type u)} {A B : Sheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology (Type u)}
    {Φ : SectionMap ((complementOpens (ξ' ≫ g) f).ι ≫ (ξ' ≫ g).fromSpecStrictLocalization ≫ p) G.obj A.obj} (HΦ : Φ.IsInverseImage)
    (e : (etalePullback (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn).hom).obj A ≅
      (etalePullback (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn).hom).obj B) :
    RestrictsBijectively (complementMap g ξ' f) B := by
  let K := kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn
  let r := complementMap g ξ' f
  have hKe : Etale K.hom := K.prop
  have hKe' : Etale ((Scheme.Etale.pullback r).obj K).hom := ((Scheme.Etale.pullback r).obj K).prop
  -- the sections over `K`
  let Θ₀ : SectionMap r A.obj ((etalePullback r).obj A).obj := SectionMap.ofFamily (etaleUnitApp r A) (isInverseImageMap_unit r A).naturality
  have hA := bijective_family_kummer w ξ' hf hf' hξ hn HΦ (Θ := Θ₀) (SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit r A))
  have hA' : RestrictsBijectively (pullback.fst K.hom r) ((etalePullback K.hom).obj A) :=
    (SectionMap.bijective_app_iff (SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit r A)) (W := K)
      (V := (Scheme.Etale.pullback r).obj K) (pullback.fst K.hom r) pullback.condition).1 hA
  let Θ : SectionMap r B.obj ((etalePullback r).obj B).obj := SectionMap.ofFamily (etaleUnitApp r B) (isInverseImageMap_unit r B).naturality
  have HΘ : Θ.IsInverseImage := SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit r B)
  have hK : Function.Bijective (Θ.family K) :=
    (SectionMap.bijective_app_iff HΘ (W := K) (V := (Scheme.Etale.pullback r).obj K) (pullback.fst K.hom r) pullback.condition).2
      (hA'.of_iso e)
  -- the sections over `Ū`
  let V := Scheme.Etale.top (complementOpens (ξ' ≫ g) f : Scheme.{u})
  have hVs : IsSeparated V.hom := inferInstanceAs (IsSeparated (𝟙 _))
  have hV : Scheme.Etale.IsCoveredBy K V := fun v ↦ by
    have hKs : Surjective (kummerRestrict (ξ' ≫ g) (f := f) fun _ ↦ n) :=
      surjective_kummerRestrict (ξ' ≫ g) fun _ ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero hn)
    obtain ⟨z, hz⟩ := hKs.surj v
    let s : K ⟶ V := (Scheme.Etale.isTerminalTop _).from K
    have hs : s.left = kummerRestrict (ξ' ≫ g) (f := f) fun _ ↦ n := (Category.comp_id _).symm.trans (MorphismProperty.Over.w s)
    exact ⟨s, z, (congr($hs z)).trans hz⟩
  have key := Θ.bijective_family_of_isCoveredBy ((isSheaf_iff_isSheaf_of_type _ _).1 B.property)
    ((isSheaf_iff_isSheaf_of_type _ _).1 ((etalePullback r).obj B).property) hK hV
    fun a b ↦ isCoveredBy_kummer_fibreOver (ξ' ≫ g) (fun _ ↦ hn) hf hξ a b
  have hm : r ≫ V.hom = (Scheme.Etale.top (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u})).hom ≫ r :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  refine (SectionMap.bijective_app_top_iff HΘ hm).1 ?_
  have hj := Scheme.Etale.pullbackTopIso_inv_eq r
  let j : Scheme.Etale.top (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}) ≅ (Scheme.Etale.pullback r).obj V :=
    (Scheme.Etale.pullbackTopIso r).symm
  have h₁ : Θ.app (W := V) (V := Scheme.Etale.top (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u})) r hm =
      ((etalePullback r).obj B).obj.map j.hom.op ∘ Θ.family V := by
    funext x
    refine (Θ.map_family j.hom r hm ?_ x).symm
    change (Scheme.Etale.pullbackTopIso r).inv.left ≫ _ = _
    rw [hj]
    exact pullback.lift_fst _ _ _
  rw [h₁]
  exact ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso (((etalePullback r).obj B).obj.map j.hom.op)))).comp key

end Kummer

section Near

/-- An isomorphism of sheaves sends global sections to global sections. -/
lemma exists_globalSection_of_iso {T : Scheme.{u}} {A B : Sheaf T.smallEtaleTopology (Type u)} (i : A ≅ B) (z : ∀ U, A.obj.obj U)
    (hz : ∀ ⦃U V : T.Etaleᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (z U) = z V) :
    ∃ z' : ∀ U, B.obj.obj U, ∀ ⦃U V : T.Etaleᵒᵖ⦄ (f : U ⟶ V), B.obj.map f (z' U) = z' V := by
  refine ⟨fun U ↦ i.hom.hom.app U (z U), fun U V f ↦ ?_⟩
  rw [← NatTrans.naturality_apply, hz]

/-- A section over an étale scheme `K` of an inverse image gives a global section of the inverse image on `K`. -/
lemma exists_globalSection_etalePullback {T T' : Scheme.{u}} (q : T' ⟶ T) (K : T'.Etale) [Etale K.hom]
    (D : Sheaf T.smallEtaleTopology (Type u)) (x : ((etalePullback q).obj D).obj.obj (op K)) :
    ∃ x' : ∀ U, ((etalePullback (K.hom ≫ q)).obj D).obj.obj U,
      ∀ ⦃U V : K.left.Etaleᵒᵖ⦄ (f : U ⟶ V), ((etalePullback (K.hom ≫ q)).obj D).obj.map f (x' U) = x' V := by
  let E := (etalePullback q).obj D
  let i : (Scheme.etaleRestrict K.hom).obj E ≅ (etalePullback (K.hom ≫ q)).obj D :=
    ((Scheme.etalePullbackIsoRestrict K.hom).app E).symm ≪≫ (Scheme.etalePullbackComp K.hom q).app D
  let c (U : K.left.Etale) : (Scheme.Etale.map K.hom).obj U ⟶ K := MorphismProperty.Over.homMk U.hom rfl
  let x₀ (U : K.left.Etaleᵒᵖ) : ((Scheme.etaleRestrict K.hom).obj E).obj.obj U := E.obj.map (c U.unop).op x
  refine ⟨fun U ↦ i.hom.hom.app U (x₀ U), fun U V f ↦ ?_⟩
  rw [← NatTrans.naturality_apply]
  congr 1
  change E.obj.map ((Scheme.Etale.map K.hom).map f.unop).op (E.obj.map (c U.unop).op x) = E.obj.map (c V.unop).op x
  rw [← Functor.map_comp_apply, ← op_comp]
  have h : (Scheme.Etale.map K.hom).map f.unop ≫ c U.unop = c V.unop := MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f.unop)
  rw [h]

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {g : X' ⟶ X} {t : S' ⟶ S} {p : X ⟶ S} {p' : X' ⟶ S'}
  (wS : g ≫ p = p' ≫ t) (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  (hf : IsStrictNormalCrossings p f) (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f))
  (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i}) {U : Scheme.{u}} {i : U ⟶ X} [IsOpenImmersion i]
  (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {G : S.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S.smallEtaleTopology (G ⋙ forget GrpCat)) {U₁ : Scheme.{u}} (u : U ⟶ U₁)
  {F : U₁.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U₁.smallEtaleTopology (F ⋙ forget GrpCat))
  {Φ₀ : SectionMap (i ≫ p) (G ⋙ forget GrpCat) (Scheme.etalePullbackGroup u hF ⋙ forget GrpCat)} (H₀ : Φ₀.IsInverseImage)
  (hΦ₀ : Φ₀.IsGroupMap) (hGc : IsConstructibleSheaf (groupSheaf (Scheme.isSheaf_etalePullbackGroup ((ξ' ≫ g) ≫ p).fromSpecStrictLocalization hG)))

include wS hf hf' hξ hG hF H₀ hΦ₀ hGc in
/-- XIII 2.4 1), case a): for two torsors `P`, `Q` under `F`, tame near a point of the divisor, the sections of `Hom(P, Q)` on `Ū` and of its
inverse image on `Ū'` are the same. -/
theorem restrictsBijectively_homSheaf_fromBase (P Q : Torsor U₁.smallEtaleTopology F)
    (hP : IsTameNear (ξ' ≫ g) p hi ((etalePullback u).obj P.toSheaf)) (hQ : IsTameNear (ξ' ≫ g) p hi ((etalePullback u).obj Q.toSheaf)) :
    RestrictsBijectively (complementMap g ξ' f)
      ((etalePullback (complementToOpen (ξ' ≫ g) hi)).obj ((etalePullback u).obj (Torsor.homSheaf P Q))) := by
  let q := complementToOpen (ξ' ≫ g) hi
  have hF₁ := Scheme.isSheaf_etalePullbackGroup u hF
  have hA := Scheme.isSheaf_etalePullbackGroup q hF₁
  have Hq := SectionMap.isInverseImage_unitGroup (m := q) hF₁
  have hΦq := SectionMap.isGroupMap_unitGroup (m := q) hF₁
  have hqp := complementToOpen_comp_comp hi (ξ' ≫ g) p
  have HΦ := H₀.comp Hq _ hqp
  have hΦ := hΦ₀.comp hΦq _ hqp
  obtain ⟨Φ₁, h₁, h₂⟩ := exists_sectionMap_complementToStrict ξ' hG hA HΦ hΦ
  have key (R : Torsor U₁.smallEtaleTopology F) (hR : IsTameNear (ξ' ≫ g) p hi ((etalePullback u).obj R.toSheaf)) :=
    (isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf (ξ' ≫ g) hf hξ _ hA h₁ h₂ hGc
      (etalePullbackTorsor q hF₁ (etalePullbackTorsor u hF R))).1 hR
  obtain ⟨k, hk, ⟨x⟩⟩ := key P hP
  obtain ⟨l, hl, ⟨y⟩⟩ := key Q hQ
  -- a common Kummer covering
  have hkl : IsUnit ((k * l : ℕ) : (ξ' ≫ g).strictLocalization) := by
    rw [Nat.cast_mul]
    exact hk.mul hl
  let K := kummerEtale (ξ' ≫ g) f (fun _ ↦ k * l) (fun _ ↦ hkl)
  have hK : Etale K.hom := K.prop
  have hmap {m : ℕ} (hm : IsUnit (m : (ξ' ≫ g).strictLocalization)) (hd : m ∣ k * l) :
      Nonempty (K ⟶ kummerEtale (ξ' ≫ g) f (fun _ ↦ m) fun _ ↦ hm) :=
    ⟨MorphismProperty.Over.homMk (kummerOpenHom (ξ' ≫ g) (kummerPow (ξ' ≫ g) fun _ ↦ hd)) (kummerOpenHom_kummerRestrict _ _)⟩
  obtain ⟨a⟩ := hmap hk (dvd_mul_right k l)
  obtain ⟨b⟩ := hmap hl (dvd_mul_left l k)
  let c := (K.hom ≫ q) ≫ u
  have hsec (R : Torsor U₁.smallEtaleTopology F) (z : ((etalePullback q).obj ((etalePullback u).obj R.toSheaf)).obj.obj (op K)) :
      ∃ z' : ∀ U, ((etalePullback c).obj R.toSheaf).obj.obj U,
        ∀ ⦃U V : K.left.Etaleᵒᵖ⦄ (f : U ⟶ V), ((etalePullback c).obj R.toSheaf).obj.map f (z' U) = z' V := by
    obtain ⟨z₀, hz₀⟩ := exists_globalSection_etalePullback q K ((etalePullback u).obj R.toSheaf) z
    exact exists_globalSection_of_iso ((Scheme.etalePullbackComp (K.hom ≫ q) u).app R.toSheaf) z₀ hz₀
  obtain ⟨x', hx'⟩ := hsec P (((etalePullback q).obj ((etalePullback u).obj P.toSheaf)).obj.map a.op x)
  obtain ⟨y', hy'⟩ := hsec Q (((etalePullback q).obj ((etalePullback u).obj Q.toSheaf)).obj.map b.op y)
  obtain ⟨e₁⟩ := nonempty_etalePullback_homSheaf_iso c P Q x' hx'
  obtain ⟨e₂⟩ := nonempty_etalePullback_torsor_iso c Q hF y' hy'
  let j (A : Sheaf U₁.smallEtaleTopology (Type u)) :
      (etalePullback K.hom).obj ((etalePullback q).obj ((etalePullback u).obj A)) ≅ (etalePullback c).obj A :=
    (Scheme.etalePullbackComp K.hom q).app ((etalePullback u).obj A) ≪≫ (Scheme.etalePullbackComp (K.hom ≫ q) u).app A
  exact restrictsBijectively_of_kummer wS ξ' hf hf' hξ hkl (G := groupSheaf hG)
    (A := (etalePullback q).obj ((etalePullback u).obj (groupSheaf hF))) HΦ
    (j (groupSheaf hF) ≪≫ e₂.symm ≪≫ e₁.symm ≪≫ (j (Torsor.homSheaf P Q)).symm)

end Near

section Chart

variable {X S : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {U : Scheme.{u}}
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {G : S.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S.smallEtaleTopology (G ⋙ forget GrpCat)) {U₁ : Scheme.{u}} (u : U ⟶ U₁)
  {F : U₁.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U₁.smallEtaleTopology (F ⋙ forget GrpCat))
  {Φ₀ : SectionMap (i ≫ p) (G ⋙ forget GrpCat) (Scheme.etalePullbackGroup u hF ⋙ forget GrpCat)} (H₀ : Φ₀.IsInverseImage)
  (hΦ₀ : Φ₀.IsGroupMap) (hGc : IsConstructibleSheaf (groupSheaf hG))

include hf hG hF H₀ hΦ₀ hGc in
/-- XIII 2.4 1), case a), when the divisor has strictly normal crossings and `F` is the inverse image of a constructible group on `S`: for
two torsors `P`, `Q` under `F`, tame near each point, the sheaf `Hom(P, Q)` is cohomologically proper in dimension `≤ 0`. Here `F`, `P` and `Q`
are inverse images along a map `u : U ⟶ U₁`. -/
theorem isCohomologicallyProperLEZero_homSheaf_chart_fromBase (P Q : Torsor U₁.smallEtaleTopology F)
    (hP : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X), IsTameNear ξ p hi ((etalePullback u).obj P.toSheaf))
    (hQ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X), IsTameNear ξ p hi ((etalePullback u).obj Q.toSheaf)) :
    IsCohomologicallyProperLEZero p i ((etalePullback u).obj (Torsor.homSheaf P Q)) := by
  intro S' X' U' t p' g h i' hX hU
  have hqc := quasiCompact_of_range_eq hi
  have hi'o : IsOpenImmersion i' := MorphismProperty.of_isPullback hU ‹IsOpenImmersion i›
  have hf' : IsStrictNormalCrossings p' (pullbackFunctions g f) := hf.of_isPullback hX
  have hi' : Set.range i' = (⨅ j, X'.basicOpen (pullbackFunctions g f j) : X'.Opens) := by
    ext z
    have h₁ : z ∈ Set.range i' ↔ g z ∈ Set.range i := by
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨h w, by rw [← Scheme.Hom.comp_apply, hU.w, Scheme.Hom.comp_apply]⟩
      · rintro ⟨w, hw⟩
        obtain ⟨w', -, hw'⟩ := Scheme.exists_preimage_of_isPullback hU w z hw
        exact ⟨w', hw'⟩
    rw [h₁, hi, Opens.coe_iInf, Opens.coe_iInf, Set.mem_iInter, Set.mem_iInter]
    refine forall_congr' fun j ↦ ?_
    have h₅ : z ∈ g ⁻¹ᵁ X.basicOpen (f j) ↔ z ∈ X'.basicOpen (g.appTop (f j)) := by rw [Scheme.preimage_basicOpen_top]
    exact h₅
  refine Scheme.isIso_etaleBaseChangeMap_of_forall_bijective_of_quasiSeparated _ hU fun Ω _ _ y ↦ ?_
  rw [Scheme.bijective_etaleSquareRestrict_iff]
  let H := (etalePullback u).obj (Torsor.homSheaf P Q)
  let x := y ≫ g
  let q := Scheme.strictLocalizationPullbackMap hU.w y
  let B := (etalePullback (pullback.snd x.fromSpecStrictLocalization i)).obj H
  by_cases hξ : x.imagePoint ∈ ⋃ j, X.zeroLocus {f j}
  · -- on the divisor
    have hGc' := isConstructibleSheaf_etalePullback (x ≫ p).fromSpecStrictLocalization hGc
    have h₁ := restrictsBijectively_homSheaf_fromBase hX.w y hf hf' hξ hi hG u hF H₀ hΦ₀ hGc' P Q (hP Ω x) (hQ Ω x)
    let c := complementIso x hi
    let c' := complementIso y hi'
    have hc : complementMap g y f ≫ c.hom = c'.hom ≫ q := complementMap_comp_complementIso g y hi hi' hU.w
    have h₂ : RestrictsBijectively (complementMap g y f) ((etalePullback c.hom).obj B) := by
      rw [RestrictsBijectively.comp_sheaf_iff]
      exact h₁
    have h₃ : RestrictsBijectively (c'.hom ≫ q) B := ((RestrictsBijectively.of_isIso c.hom B).comp_iff_left.2 h₂).of_eq hc
    exact (RestrictsBijectively.of_isIso c'.hom _).comp_iff_right.1 h₃
  · -- off the divisor
    have hmem {Z : Scheme.{u}} {ξ : Spec (.of Ω) ⟶ Z} {φ : ι → Γ(Z, ⊤)} (h : ∀ j, ξ.imagePoint ∉ Z.zeroLocus {φ j}) :
        ξ.imagePoint ∈ (⨅ j, Z.basicOpen (φ j) : Z.Opens) := by
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
      intro j
      have hj := h j
      rw [Scheme.zeroLocus_singleton] at hj
      exact not_not.1 hj
    have hx₁ (j) : x.imagePoint ∉ X.zeroLocus {f j} := fun h ↦ hξ (Set.mem_iUnion.2 ⟨j, h⟩)
    have hy₁ (j) : y.imagePoint ∉ X'.zeroLocus {pullbackFunctions g f j} := fun h ↦ hx₁ j (by
      have h₁ := (mem_zeroLocus_appTop_iff (f j) y.imagePoint).1 h
      rwa [Scheme.Hom.imagePoint_comp])
    have hiso {Z V : Scheme.{u}} {ξ : Spec (.of Ω) ⟶ Z} {φ : ι → Γ(Z, ⊤)} {k : V ⟶ Z} [IsOpenImmersion k]
        (hk : Set.range k = (⨅ j, Z.basicOpen (φ j) : Z.Opens)) (h : ∀ j, ξ.imagePoint ∉ Z.zeroLocus {φ j}) :
        IsIso (pullback.fst ξ.fromSpecStrictLocalization k) := by
      refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Opens.ext (Set.eq_univ_of_forall fun z ↦ ?_))
      change z ∈ Set.range (pullback.fst ξ.fromSpecStrictLocalization k)
      rw [Scheme.Pullback.range_fst, Set.mem_preimage, hk]
      exact fromSpecStrictLocalization_mem_opens ξ (hmem h) z
    let a := pullback.fst x.fromSpecStrictLocalization i
    let a' := pullback.fst y.fromSpecStrictLocalization i'
    have ha : IsIso a := hiso hi hx₁
    have ha' : IsIso a' := hiso hi' hy₁
    have hq : q ≫ a = a' ≫ g.strictLocalizationMap y := Scheme.strictLocalizationPullbackMap_fst hU.w y
    let C := (etalePullback (inv a)).obj B
    let eB : (etalePullback a).obj C ≅ B := (Scheme.etalePullbackComp a (inv a)).app B ≪≫
      eqToIso (by rw [IsIso.hom_inv_id]) ≪≫ etalePullbackIdIso B
    have hloc : IsLocalHom (tameComparisonHom g y).hom := isLocalHom_tameComparisonHom g y
    have h₁ : RestrictsBijectively (g.strictLocalizationMap y) C :=
      (RestrictsBijectively.of_isLocalHom (tameComparisonHom g y) C).of_eq (specMap_tameComparisonHom g y)
    have h₂ : RestrictsBijectively (a' ≫ g.strictLocalizationMap y) C := h₁.comp_iff_left.2 (.of_isIso a' _)
    have h₃ : RestrictsBijectively q ((etalePullback a).obj C) :=
      (RestrictsBijectively.of_isIso a C).comp_iff_left.1 (h₂.of_eq hq.symm)
    exact h₃.of_iso eB

end Chart

section Global

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y) (hloc : IsLocallyInverseImageOfConstructibleGroup p U F)

include hU hY hloc in
/-- Charts of a scheme `X₁` étale over `X`, on which the divisor has strictly normal crossings and the group comes from a constructible group on a
scheme étale over `S`. -/
theorem exists_chart_homSheaf {X₁ U₁ : Scheme.{u}} (e : X₁ ⟶ X) [Etale e] (e' : U₁ ⟶ U) [Etale e'] (f₁ : U₁ ⟶ X₁)
    [IsOpenImmersion f₁] (hsq : IsPullback e' f₁ U.ι e) (x : X₁) :
    ∃ (W : Scheme.{u}) (a : W ⟶ X₁) (_ : Etale a) (_ : x ∈ Set.range a) (S₁ : Scheme.{u}) (t : S₁ ⟶ S) (_ : Etale t) (q : W ⟶ S₁)
      (_ : q ≫ t = a ≫ e ≫ p) (ι : Type) (_ : Finite ι) (f : ι → Γ(W, ⊤)) (_ : IsStrictNormalCrossings (a ≫ e ≫ p) f)
      (_ : a ⁻¹' (e ⁻¹' Y) = ⋃ j, W.zeroLocus {f j})
      (_ : Set.range (pullback.snd f₁ a) = (⨅ j, W.basicOpen (f j) : W.Opens)) (G : S₁.Etaleᵒᵖ ⥤ GrpCat.{u})
      (hG : Presieve.IsSheaf S₁.smallEtaleTopology (G ⋙ forget GrpCat)) (_ : IsConstructibleSheaf (groupSheaf hG))
      (Φ : SectionMap (pullback.snd f₁ a ≫ q) (G ⋙ forget GrpCat)
        (Scheme.etalePullbackGroup (pullback.fst f₁ a) (isSheaf_restrictGroup hF e') ⋙ forget GrpCat)),
      Φ.IsInverseImage ∧ Φ.IsGroupMap := by
  have hG₁ := isSheaf_restrictGroup hF e'
  obtain ⟨W, S₁, eW, heW, t₁, ht₁, q, w₀, ι, hι, f, G, hG, Φ₀, hw₀, hqt, hf, hYW, hGc, HΦ₀, hΦ₀⟩ := exists_chart_fromBase hY hloc (e x)
  let W₁ := pullback eW e
  let gW : W₁ ⟶ W := pullback.fst eW e
  let aW : W₁ ⟶ X₁ := pullback.snd eW e
  have hgW : gW ≫ eW = aW ≫ e := pullback.condition
  obtain ⟨w₁, -, hw₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := eW) (g := e) w₀ x hw₀
  let f₂ : ι → Γ(W₁, ⊤) := pullbackFunctions gW f
  have hf₂ : IsStrictNormalCrossings (aW ≫ e ≫ p) f₂ := by
    have h₂ := hf.comp_etale gW
    rwa [reassoc_of% hgW] at h₂
  have hYW₁ : aW ⁻¹' (e ⁻¹' Y) = ⋃ j, W₁.zeroLocus {f₂ j} := by
    ext z
    have h₂ : e (aW z) = eW (gW z) := by rw [← Scheme.Hom.comp_apply, ← hgW, Scheme.Hom.comp_apply]
    have h₃ : z ∈ aW ⁻¹' (e ⁻¹' Y) ↔ gW z ∈ eW ⁻¹' Y := by
      change e (aW z) ∈ Y ↔ eW (gW z) ∈ Y
      rw [h₂]
    rw [h₃, hYW, Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm
  -- the open subset
  let u := pullback.fst f₁ aW
  let i := pullback.snd f₁ aW
  have hui : u ≫ f₁ = i ≫ aW := pullback.condition
  have hrange (z : X₁) : z ∈ Set.range f₁ ↔ e z ∈ U := by
    constructor
    · rintro ⟨y, rfl⟩
      have h₂ : e (f₁ y) = U.ι (e' y) := by rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
      rw [h₂]
      exact (e' y).2
    · intro hz
      obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback hsq ⟨e z, hz⟩ z rfl
      exact ⟨y, hy⟩
  have hi : Set.range i = (⨅ j, W₁.basicOpen (f₂ j) : W₁.Opens) := by
    refine range_eq_iInf_basicOpen hU (aW ≫ e) ?_ i fun z ↦ by
      rw [Scheme.Pullback.range_snd, Set.mem_preimage, hrange, Scheme.Hom.comp_apply]
    rw [← hYW₁]
    ext z
    change (aW ≫ e) z ∈ Y ↔ e (aW z) ∈ Y
    rw [Scheme.Hom.comp_apply]
  -- the group comes from `S₁`
  let m₀ : pullback f₁ aW ⟶ pullback U.ι eW := pullback.lift (u ≫ e') (i ≫ gW) (by
    rw [Category.assoc, hsq.w, reassoc_of% hui, Category.assoc, hgW])
  have hm₁ : m₀ ≫ pullback.fst U.ι eW = u ≫ e' := pullback.lift_fst _ _ _
  have hm₂ : m₀ ≫ pullback.snd U.ι eW = i ≫ gW := pullback.lift_snd _ _ _
  let Φe : SectionMap e' (F ⋙ forget GrpCat) (restrictGroup F e' ⋙ forget GrpCat) :=
    (SectionMap.id (F ⋙ forget GrpCat)).restrictTarget e' e' (Category.comp_id e')
  have HΦe : Φe.IsInverseImage := SectionMap.isInverseImage_id.restrictTarget e' e' (Category.comp_id e')
  have hΦe : SectionMap.IsGroupMap (G' := restrictGroup F e') Φe := SectionMap.isGroupMap_id.restrictTarget e' e' (Category.comp_id e')
  have Hu := SectionMap.isInverseImage_unitGroup (m := u) hG₁
  have hΦu := SectionMap.isGroupMap_unitGroup (m := u) hG₁
  have HΦu := HΦe.comp Hu (u ≫ e') rfl
  have hΦu' := hΦe.comp hΦu (u ≫ e') rfl
  let Φr := (Φe.comp (SectionMap.unitGroup u hG₁) (u ≫ e') rfl).restrictSource (pullback.fst U.ι eW) m₀ hm₁
  have HΦr : Φr.IsInverseImage := HΦu.restrictSource _ _ _
  have hΦr : SectionMap.IsGroupMap (G := restrictGroup F (pullback.fst U.ι eW)) Φr := hΦu'.restrictSource _ _ _
  have hcomp : m₀ ≫ pullback.snd U.ι eW ≫ q = i ≫ gW ≫ q := by rw [reassoc_of% hm₂]
  have hq₁ : (gW ≫ q) ≫ t₁ = aW ≫ e ≫ p := by rw [Category.assoc, hqt, reassoc_of% hgW]
  exact ⟨W₁, aW, inferInstance, ⟨w₁, hw₁⟩, S₁, t₁, ht₁, gW ≫ q, hq₁, ι, hι, f₂, hf₂, hYW₁, hi, G, hG, hGc, _, HΦ₀.comp HΦr _ hcomp,
    hΦ₀.comp hΦr _ hcomp⟩

include hF hU hY hloc in
/-- **XIII 2.4 1), case a)**: let `F` be a sheaf of groups on `U` which is, locally for the étale topology on `X` and on `S`, the inverse image of
a constructible sheaf of groups on `S`. For two torsors `P`, `Q` under `F`, defined over a scheme `X₁` étale over `X` and tame near each point of
the charts of `X₁`, the sheaf `Hom(P, Q)` is cohomologically proper in dimension `≤ 0`. -/
theorem isCohomologicallyProperLEZero_homSheaf_of_isTameNear {X₁ U₁ : Scheme.{u}} (e : X₁ ⟶ X) [Etale e] (e' : U₁ ⟶ U) [Etale e']
    (f₁ : U₁ ⟶ X₁) [IsOpenImmersion f₁] (hsq : IsPullback e' f₁ U.ι e) (P Q : Torsor U₁.smallEtaleTopology (restrictGroup F e'))
    (hT : ∀ R ∈ ({P, Q} : Set (Torsor U₁.smallEtaleTopology (restrictGroup F e'))), ∀ ⦃W : Scheme.{u}⦄ (a : W ⟶ X₁) [Etale a]
      ⦃S₁ : Scheme.{u}⦄ (t : S₁ ⟶ S) [Etale t] (q : W ⟶ S₁) (_ : q ≫ t = a ≫ e ≫ p) (ι : Type) [Finite ι] (f : ι → Γ(W, ⊤))
      (_ : IsStrictNormalCrossings (a ≫ e ≫ p) f) (_ : a ⁻¹' (e ⁻¹' Y) = ⋃ j, W.zeroLocus {f j})
      (hi : Set.range (pullback.snd f₁ a) = (⨅ j, W.basicOpen (f j) : W.Opens)) (G : S₁.Etaleᵒᵖ ⥤ GrpCat.{u})
      (hG : Presieve.IsSheaf S₁.smallEtaleTopology (G ⋙ forget GrpCat)) (_ : IsConstructibleSheaf (groupSheaf hG))
      (Φ : SectionMap (pullback.snd f₁ a ≫ q) (G ⋙ forget GrpCat)
        (Scheme.etalePullbackGroup (pullback.fst f₁ a) (isSheaf_restrictGroup hF e') ⋙ forget GrpCat)) (_ : Φ.IsInverseImage)
      (_ : Φ.IsGroupMap) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ W),
      IsTameNear ξ q hi ((etalePullback (pullback.fst f₁ a)).obj R.toSheaf)) :
    IsCohomologicallyProperLEZero (e ≫ p) f₁ (Torsor.homSheaf P Q) := by
  choose W a ha hx S₁ t ht q hqt ι hι f hf hYW hi G hG hGc Φ HΦ hΦ using exists_chart_homSheaf hF hU hY hloc e e' f₁ hsq
  rw [isCohomologicallyProperLEZero_iff_of_etale_cover (fun x ↦ a x) fun x ↦ ⟨x, hx x⟩]
  intro x
  have hιx := hι x
  have hax := ha x
  have htx := ht x
  have hf₃ : IsStrictNormalCrossings (q x) (f x) := IsStrictNormalCrossings.of_comp_etale (t x) (by rw [hqt]; exact hf x)
  have key := isCohomologicallyProperLEZero_homSheaf_chart_fromBase hf₃ (hi x) (hG x) (pullback.fst f₁ (a x)) (isSheaf_restrictGroup hF e')
    (HΦ x) (hΦ x) (hGc x) P Q
    (hT P (Set.mem_insert _ _) (a x) (t x) (q x) (hqt x) (ι x) (f x) (hf x) (hYW x) (hi x) (G x) (hG x) (hGc x) (Φ x) (HΦ x) (hΦ x))
    (hT Q (Set.mem_insert_of_mem _ rfl) (a x) (t x) (q x) (hqt x) (ι x) (f x) (hf x) (hYW x) (hi x) (G x) (hG x) (hGc x) (Φ x) (HΦ x)
      (hΦ x))
  have key' := key.of_comp_base (t x)
  rwa [hqt] at key'

include hF hU hY hloc in
/-- **XIII 2.4 1), case a)**: let `F` be a sheaf of groups on `U` which is, locally for the étale topology on `X` and on `S`, the inverse image of
a constructible sheaf of groups on `S`. For two torsors `P`, `Q` under `F`, defined over a scheme `X₁` étale over `X` and tame, the sheaf
`Hom(P, Q)` is cohomologically proper in dimension `≤ 0`. -/
theorem isCohomologicallyProperLEZero_homSheaf_fromBase {X₁ U₁ : Scheme.{u}} (e : X₁ ⟶ X) [Etale e] (e' : U₁ ⟶ U) [Etale e'] (f₁ : U₁ ⟶ X₁)
    [IsOpenImmersion f₁] (hsq : IsPullback e' f₁ U.ι e) (P Q : Torsor U₁.smallEtaleTopology (restrictGroup F e'))
    (hP : IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ P.toSheaf) (hQ : IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ Q.toSheaf) :
    IsCohomologicallyProperLEZero (e ≫ p) f₁ (Torsor.homSheaf P Q) := by
  refine isCohomologicallyProperLEZero_homSheaf_of_isTameNear hF hU hY hloc e e' f₁ hsq P Q fun R hR W a _ S₁ t _ q hqt ι _ f hf hYW hi G hG
    hGc Φ HΦ hΦ Ω _ _ ξ ↦ ?_
  have hRt : IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ R.toSheaf := by
    rcases hR with rfl | rfl
    · exact hP
    · exact hQ
  exact (hRt.isTameNear_sheaf (hY.comp_etale e) a hYW hi (pullback.fst f₁ a) pullback.condition ξ).of_comp_etale hf hi hqt

end Global

end SGA.SGA1.ExposeXIII
