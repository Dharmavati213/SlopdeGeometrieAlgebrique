/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ConstantGroup
import SGA.Foundations.Etale.TorsorLocallyConstant
import SGA.SGA1.ExposeXIII.LocallyConstantSheaves
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCoverLimits.LimitDescent

/-!
# Torsors under a finite constant group and finite étale schemes with an action

Let `G` be a constant sheaf of groups on `X` with finite value `C` (`Scheme.ConstantGroup`).

* `exists_isTorsorAction`: a `G`-torsor is represented by a finite étale `X`-scheme `E` with an action of `C`, simply
  transitive locally.
* `isIso_galoisCoverComparison`: for such an `E`, the map `C × E ⟶ E ×_X E` of the Stacks library is an isomorphism.
* `isTorsorAction_of_isIso`: the converse.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantGroup etaleYoneda)
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X : Scheme.{u}} {C : Type u} [Group C]

/-- A torsor under a finite constant group is represented by a finite étale scheme with an action of the group. -/
theorem exists_isTorsorAction [Finite C] {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (γ : ConstantGroup G C)
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) (P : Torsor X.smallEtaleTopology G) :
    ∃ (E : X.Etale) (_ : IsFinite E.hom) (ρ : C → (E ⟶ E)) (_ : IsTorsorAction E ρ)
      (ε : ∀ U : X.Etale, (U ⟶ E) ≃ P.obj.obj (op U)),
      (∀ ⦃U V : X.Etale⦄ (a : V ⟶ U) (x : U ⟶ E), P.obj.map a.op (ε U x) = ε V (a ≫ x)) ∧
      ∀ (U : X.Etale) (x : U ⟶ E) (c : C), ε U (x ≫ ρ c) = γ.γ U c • ε U x := by
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_etaleYoneda_iso
    (Scheme.isLocallyConstantFiniteSheaf_torsor hG (γ.isLocallyConstantFiniteSheaf hG) P)
  let ε (U : X.Etale) : (U ⟶ E) ≃ P.obj.obj (op U) :=
    Equiv.ofBijective (e.hom.hom.app (op U)) (Torsor.bijective_hom_app_of_isIso e.hom (op U))
  have hε ⦃U V : X.Etale⦄ (a : V ⟶ U) (x : U ⟶ E) : P.obj.map a.op (ε U x) = ε V (a ≫ x) :=
    (NatTrans.naturality_apply e.hom.hom a.op x).symm
  let ρ (c : C) : E ⟶ E := (ε E).symm (γ.γ E c • ε E (𝟙 E))
  have hρ (U : X.Etale) (x : U ⟶ E) (c : C) : ε U (x ≫ ρ c) = γ.γ U c • ε U x := by
    rw [← hε x (ρ c)]
    simp only [ρ]
    rw [Equiv.apply_symm_apply, Torsor.map_smul', hε, Category.comp_id, γ.map_γ]
  refine ⟨E, hE, ρ, ⟨?_, fun c d ↦ ?_, fun {U} x y u ↦ ?_, fun {U} u x c h ↦ ?_, ⟨fun x ↦ ?_⟩⟩, ε, hε, hρ⟩
  · apply (ε E).injective
    rw [← Category.id_comp (ρ 1), hρ, map_one, one_smul]
  · apply (ε E).injective
    rw [← Category.id_comp (ρ (c * d)), hρ, map_mul, mul_smul, ← hρ, ← hρ, Category.assoc, Category.id_comp]
  · obtain ⟨g, hg⟩ := (P.existsUnique_smul' (ε U x) (ε U y)).exists
    obtain ⟨V, a, c, hu, hc⟩ := γ.exists_local U g u
    refine ⟨V, a, c, hu, (ε V).injective ?_⟩
    rw [← hε a y, ← hg, Torsor.map_smul', hc, hε, ← hρ, Category.assoc]
  · refine γ.eq_one U u c (P.eq_one_of_smul_eq (x := ε U x) ?_)
    rw [← hρ, h]
  · obtain ⟨V, a, v, ⟨p⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
      (P.nonemptySieve_mem (Scheme.Etale.top X)) x
    refine ⟨((ε V).symm p).left v, ?_⟩
    have h₀ : ((ε V).symm p).left ≫ E.hom = V.hom := MorphismProperty.Over.w ((ε V).symm p)
    have h₁ : ((ε V).symm p).left ≫ E.hom = a.left :=
      h₀.trans ((MorphismProperty.Over.w a).symm.trans (Category.comp_id _))
    exact (Scheme.Hom.comp_apply _ _ v).symm.trans ((congr($h₁ v)).trans hv)

section Comparison

variable {V : FiniteEtaleOver X}

instance etale_finiteEtaleOverHom (V : FiniteEtaleOver X) : Etale V.hom := V.prop.2

/-- A finite étale `X`-scheme, as an object of the étale site. -/
noncomputable abbrev finiteEtaleToEtale (V : FiniteEtaleOver X) : X.Etale := Scheme.Etale.mk V.hom

/-- A map of finite étale `X`-schemes, as a map of the étale site. -/
noncomputable def finiteEtaleToEtaleHom (a : V ⟶ V) : finiteEtaleToEtale V ⟶ finiteEtaleToEtale V :=
  MorphismProperty.Over.homMk a.left (MorphismProperty.Over.w a)

/-- If the map `C × V ⟶ V ×_X V` is an isomorphism, the action of `C` on `V` is simply transitive locally. -/
theorem isTorsorAction_of_isIso [Finite C] (act : Cᵐᵒᵖ →* Aut V) (hs : Surjective V.hom)
    (hiso : IsIso (Stacks.Descent.galoisCoverComparison V.hom
      (((MorphismProperty.Over.forget finiteEtale ⊤ X).mapAut V).comp act))) :
    IsTorsorAction (finiteEtaleToEtale V) (fun c : C ↦ finiteEtaleToEtaleHom (act (.op c⁻¹)).hom) := by
  let κ := Stacks.Descent.galoisCoverComparison V.hom
      (((MorphismProperty.Over.forget finiteEtale ⊤ X).mapAut V).comp act)
  have hκ₁ (c : C) : Sigma.ι (fun _ : C ↦ V.left) c ≫ κ ≫ pullback.fst V.hom V.hom = 𝟙 _ := by
    simp only [κ, Stacks.Descent.galoisCoverComparison]
    rw [Sigma.ι_desc_assoc, pullback.lift_fst]
    rfl
  have hκ₂ (c : C) : Sigma.ι (fun _ : C ↦ V.left) c ≫ κ ≫ pullback.snd V.hom V.hom = (act (.op c)).hom.left := by
    simp only [κ, Stacks.Descent.galoisCoverComparison]
    rw [Sigma.ι_desc_assoc, pullback.lift_snd]
    rfl
  refine ⟨?_, fun c d ↦ ?_, fun {U} x y u ↦ ?_, fun {U} u x c h ↦ ?_, hs⟩
  · refine MorphismProperty.Over.Hom.ext ?_
    change (act (.op 1⁻¹)).hom.left = 𝟙 _
    rw [inv_one, MulOpposite.op_one, map_one]
    rfl
  · refine MorphismProperty.Over.Hom.ext ?_
    change (act (.op (c * d)⁻¹)).hom.left = (act (.op d⁻¹)).hom.left ≫ (act (.op c⁻¹)).hom.left
    rw [mul_inv_rev, MulOpposite.op_mul, map_mul]
    rfl
  · have hx : x.left ≫ V.hom = U.hom := MorphismProperty.Over.w x
    have hy : y.left ≫ V.hom = U.hom := MorphismProperty.Over.w y
    let t : U.left ⟶ ∐ fun _ : C ↦ V.left := pullback.lift x.left y.left (hx.trans hy.symm) ≫ inv κ
    have ht : t ≫ κ = pullback.lift x.left y.left (hx.trans hy.symm) := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    obtain ⟨c, v, hv⟩ : ∃ (c : C) (v : V.left), Sigma.ι (fun _ : C ↦ V.left) c v = t u := by
      obtain ⟨c, v, hv⟩ := (sigmaOpenCover (fun _ : C ↦ V.left)).exists_eq (t u)
      exact ⟨c, v, hv⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := t)
      (g := Sigma.ι (fun _ : C ↦ V.left) c) u v hv.symm
    let U' := pullback t (Sigma.ι (fun _ : C ↦ V.left) c)
    have hU : Etale U.hom := U.prop
    let N : X.Etale := Scheme.Etale.mk (pullback.fst t (Sigma.ι (fun _ : C ↦ V.left) c) ≫ U.hom)
    let a : N ⟶ U := MorphismProperty.Over.homMk (pullback.fst t (Sigma.ι (fun _ : C ↦ V.left) c)) rfl
    have hc : pullback.fst t (Sigma.ι (fun _ : C ↦ V.left) c) ≫ t =
        pullback.snd t (Sigma.ι (fun _ : C ↦ V.left) c) ≫ Sigma.ι (fun _ : C ↦ V.left) c := pullback.condition
    have h₁ : a.left ≫ x.left = pullback.snd t (Sigma.ι (fun _ : C ↦ V.left) c) := by
      have : t ≫ κ ≫ pullback.fst V.hom V.hom = x.left := by rw [reassoc_of% ht, pullback.lift_fst]
      rw [← this]
      change pullback.fst t (Sigma.ι (fun _ : C ↦ V.left) c) ≫ _ = _
      rw [reassoc_of% hc, hκ₁, Category.comp_id]
    have h₂ : a.left ≫ y.left = pullback.snd t (Sigma.ι (fun _ : C ↦ V.left) c) ≫ (act (.op c)).hom.left := by
      have : t ≫ κ ≫ pullback.snd V.hom V.hom = y.left := by rw [reassoc_of% ht, pullback.lift_snd]
      rw [← this]
      change pullback.fst t (Sigma.ι (fun _ : C ↦ V.left) c) ≫ _ = _
      rw [reassoc_of% hc, hκ₂]
    refine ⟨N, a, c⁻¹, ⟨z, hz⟩, MorphismProperty.Over.Hom.ext ?_⟩
    change a.left ≫ y.left = a.left ≫ x.left ≫ (act (.op c⁻¹⁻¹)).hom.left
    rw [inv_inv, reassoc_of% h₁, h₂]
  · have h₁ : x.left ≫ (act (.op c⁻¹)).hom.left = x.left := congrArg (fun m ↦ m.left) h
    have h₂ : x.left ≫ Sigma.ι (fun _ : C ↦ V.left) c⁻¹ = x.left ≫ Sigma.ι (fun _ : C ↦ V.left) 1 := by
      rw [← cancel_mono κ]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hκ₁, hκ₁]
      · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hκ₂, hκ₂, h₁, MulOpposite.op_one, map_one]
        exact (Category.comp_id _).symm
    have h₃ : Sigma.ι (fun _ : C ↦ V.left) c⁻¹ (x.left u) = Sigma.ι (fun _ : C ↦ V.left) 1 (x.left u) := by
      have := congr($h₂ u)
      rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this
    by_contra hne
    exact hne (inv_eq_one.1 (congrArg (fun p : Sigma fun _ : C ↦ V.left ↦ p.1)
      ((sigmaι_eq_iff (fun _ : C ↦ V.left) c⁻¹ 1 _ _).1 h₃)))

/-- A finite étale scheme with an action of `C`, as an object of the category of finite étale schemes. -/
noncomputable def etaleToFiniteEtale (E : X.Etale) [IsFinite E.hom] : FiniteEtaleOver X :=
  MorphismProperty.Over.mk ⊤ E.hom ⟨‹_›, E.prop⟩

variable {E : X.Etale} [IsFinite E.hom] {ρ : C → (E ⟶ E)} (hρ : IsTorsorAction E ρ)

/-- The action of `C` on a finite étale scheme, as used in the Stacks library. -/
noncomputable def finiteEtaleAction : Cᵐᵒᵖ →* Aut (etaleToFiniteEtale E) where
  toFun c :=
    { hom := MorphismProperty.Over.homMk (ρ c.unop⁻¹).left (MorphismProperty.Over.w (ρ c.unop⁻¹))
      inv := MorphismProperty.Over.homMk (ρ c.unop).left (MorphismProperty.Over.w (ρ c.unop))
      hom_inv_id := by
        refine MorphismProperty.Over.Hom.ext ?_
        change (ρ c.unop⁻¹ ≫ ρ c.unop).left = 𝟙 _
        rw [← hρ.mul, mul_inv_cancel, hρ.one]
        rfl
      inv_hom_id := by
        refine MorphismProperty.Over.Hom.ext ?_
        change (ρ c.unop ≫ ρ c.unop⁻¹).left = 𝟙 _
        rw [← hρ.mul, inv_mul_cancel, hρ.one]
        rfl }
  map_one' := by
    refine Iso.ext (MorphismProperty.Over.Hom.ext ?_)
    change (ρ (1 : C)⁻¹).left = 𝟙 _
    rw [inv_one, hρ.one]
    rfl
  map_mul' c d := by
    refine Iso.ext (MorphismProperty.Over.Hom.ext ?_)
    change (ρ (d.unop * c.unop)⁻¹).left = (ρ d.unop⁻¹ ≫ ρ c.unop⁻¹).left
    rw [mul_inv_rev, hρ.mul]

include hρ in
/-- For a finite étale `E ⟶ X` with an action of `C`, simply transitive locally, the map `C × E ⟶ E ×_X E` is an
isomorphism. -/
theorem isIso_galoisCoverComparison [Finite C] :
    IsIso (Stacks.Descent.galoisCoverComparison (etaleToFiniteEtale E).hom
      (((MorphismProperty.Over.forget finiteEtale ⊤ X).mapAut (etaleToFiniteEtale E)).comp
        (finiteEtaleAction hρ))) := by
  have hE : Etale E.hom := E.prop
  have hw (c : C) : (ρ c⁻¹).left ≫ E.hom = E.hom := MorphismProperty.Over.w (ρ c⁻¹)
  let s (c : C) : E.left ⟶ pullback E.hom E.hom :=
    pullback.lift (𝟙 _) (ρ c⁻¹).left ((Category.id_comp _).trans (hw c).symm)
  have hs₁ (c : C) : s c ≫ pullback.fst E.hom E.hom = 𝟙 _ := pullback.lift_fst _ _ _
  have hs₂ (c : C) : s c ≫ pullback.snd E.hom E.hom = (ρ c⁻¹).left := pullback.lift_snd _ _ _
  have hopen (c : C) : IsOpenImmersion (s c) := by
    have h₁ : Etale (s c ≫ pullback.fst E.hom E.hom) := by rw [hs₁]; infer_instance
    have : Etale (s c) :=
      MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _ (pullback.fst E.hom E.hom) inferInstance h₁
    have : Mono (s c) := mono_of_mono_fac (hs₁ c)
    exact IsOpenImmersion.of_flat_of_mono (s c)
  -- sections of `E ×_X E` over the étale scheme `E ×_X E`
  let Z : X.Etale := Scheme.Etale.mk (pullback.fst E.hom E.hom ≫ E.hom)
  let x : Z ⟶ E := MorphismProperty.Over.homMk (pullback.fst E.hom E.hom) rfl
  let y : Z ⟶ E := MorphismProperty.Over.homMk (pullback.snd E.hom E.hom) pullback.condition.symm
  have hsurj (z : ↥(pullback E.hom E.hom)) : ∃ c, z ∈ Set.range (s c) := by
    obtain ⟨V, a, c, ⟨v, rfl⟩, hc⟩ := hρ.exists_local x y z
    have hc' : a.left ≫ pullback.snd E.hom E.hom = a.left ≫ pullback.fst E.hom E.hom ≫ (ρ c).left :=
      congrArg (fun m ↦ m.left) hc
    refine ⟨c⁻¹, (a.left ≫ pullback.fst E.hom E.hom) v, ?_⟩
    have h₁ : (a.left ≫ pullback.fst E.hom E.hom) ≫ s c⁻¹ = a.left := by
      apply pullback.hom_ext
      · rw [Category.assoc, hs₁]
        exact Category.comp_id _
      · rw [Category.assoc, hs₂, inv_inv, Category.assoc, hc']
    exact (Scheme.Hom.comp_apply _ _ v).symm.trans congr($h₁ v)
  have hdisj : Pairwise (Function.onFun Disjoint fun c ↦ Set.range (s c)) := by
    intro c d hcd
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := s c) (g := s d) p q hq.symm
    let N : X.Etale := Scheme.Etale.mk (pullback.fst (s c) (s d) ≫ E.hom)
    let u : N ⟶ E := MorphismProperty.Over.homMk (pullback.fst (s c) (s d)) rfl
    have hc₁ : pullback.fst (s c) (s d) = pullback.snd (s c) (s d) := by
      have := congrArg (· ≫ pullback.fst E.hom E.hom) (pullback.condition (f := s c) (g := s d))
      simpa only [Category.assoc, hs₁, Category.comp_id] using this
    have hc₂ : pullback.fst (s c) (s d) ≫ (ρ c⁻¹).left = pullback.fst (s c) (s d) ≫ (ρ d⁻¹).left := by
      have := congrArg (· ≫ pullback.snd E.hom E.hom) (pullback.condition (f := s c) (g := s d))
      simp only [Category.assoc, hs₂] at this
      rw [this, hc₁]
    exact hcd (inv_injective (hρ.eq t u c⁻¹ d⁻¹ (MorphismProperty.Over.Hom.ext hc₂)))
  change IsIso (Sigma.desc s)
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨isOpenImmersion_sigmaDesc _ s hdisj, ⟨fun z ↦ ?_⟩⟩
  obtain ⟨c, p, hp⟩ := hsurj z
  refine ⟨Sigma.ι (fun _ : C ↦ E.left) c p, ?_⟩
  rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, hp]

end Comparison

end SGA.SGA1.ExposeXIII
