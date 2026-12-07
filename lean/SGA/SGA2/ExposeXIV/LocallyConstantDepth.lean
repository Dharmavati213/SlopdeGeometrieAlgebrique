/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.HomotopicalDepth
import SGA.SGA2.ExposeXIV.ConstantSheafDepth
import SGA.Foundations.Etale.FrameTorsor

/-!
# SGA 2, XIV.1: étale depth of locally constant sheaves of sets

Let `V` be an open subset of `T`, with complement `Y`.

* `hasEtaleDepth_iff_locallyConstant`: the étale `Y`-depth of a constant sheaf, with locally constant functions;
* `hasEtaleDepth_of_isLocallyConstantFiniteSheaf`: if constant sheaves with finite values have étale `Y`-depth `≥ n`
  (`n ≤ 2`), then locally constant sheaves with finite values have it too;
* `hasEtaleDepth_constantSheaf_of_injective`: it is enough to take one large set of values;
* `isLocallyConstantFiniteSheaf_of_frames`: a sheaf with numberings near each point is locally constant.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open SGA.SGA1.ExposeV SGA.SGA1.ExposeXIII

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

variable {T : Scheme.{u}} {V : T.Opens}

/-- The depth of isomorphic sheaves is the same. -/
theorem HasEtaleDepth.of_iso {F F' : Sheaf T.smallEtaleTopology (Type u)} (e : F ≅ F') {n : ℕ}
    (h : HasEtaleDepth V F n) : HasEtaleDepth V F' n := by
  intro W W' i hi
  have hb (M : T.Etale) : Function.Bijective (e.hom.hom.app (op M)) := RestrictsBijectively.bijective_hom_app e _
  have hc : e.hom.hom.app (op W') ∘ F.obj.map i.op = F'.obj.map i.op ∘ e.hom.hom.app (op W) := by
    funext x
    exact NatTrans.naturality_apply e.hom.hom i.op x
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h₁ := (hb W').1.comp ((h i hi).1 hn)
    rw [hc] at h₁
    exact Function.Injective.of_comp_right h₁ (hb W).2
  · have h₁ := (hb W').comp ((h i hi).2 hn)
    rw [hc] at h₁
    exact (Function.Bijective.of_comp_iff _ (hb W)).1 h₁

section Constant

variable {A : Sheaf T.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E)

/-- The sections of a constant sheaf are the locally constant functions. -/
def constantSectionsEquiv (W : T.Etale) : A.obj.obj (op W) ≃ LocallyConstant W.left E :=
  Equiv.ofBijective (fun x ↦ ⟨κ.val x, κ.isLocallyConstant_val x⟩)
    ⟨fun x y h ↦ κ.ext fun w ↦ congrArg (fun f : LocallyConstant W.left E ↦ f w) h, fun f ↦ by
      obtain ⟨x, hx⟩ := κ.exists_val_eq f f.isLocallyConstant
      exact ⟨x, LocallyConstant.ext fun w ↦ congrFun hx w⟩⟩

theorem constantSectionsEquiv_map {W W' : T.Etale} (b : W' ⟶ W) (x : A.obj.obj (op W)) :
    constantSectionsEquiv κ W' (A.obj.map b.op x) =
      (constantSectionsEquiv κ W x).comap ⟨b.left, b.left.continuous⟩ :=
  LocallyConstant.ext fun w ↦ κ.val_map b x w

include κ in
/-- The étale depth of a constant sheaf: locally constant functions extend. -/
theorem hasEtaleDepth_iff_locallyConstant (n : ℕ) : HasEtaleDepth V A n ↔
    ∀ ⦃W W' : T.Etale⦄ (i : W' ⟶ W), IsOpenPart V i →
      (1 ≤ n → Function.Injective fun f : LocallyConstant W.left E ↦ f.comap ⟨i.left, i.left.continuous⟩) ∧
      (2 ≤ n → Function.Bijective fun f : LocallyConstant W.left E ↦ f.comap ⟨i.left, i.left.continuous⟩) := by
  refine forall_congr' fun W ↦ forall_congr' fun W' ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  have hc : constantSectionsEquiv κ W' ∘ A.obj.map i.op =
      (fun f : LocallyConstant W.left E ↦ f.comap ⟨i.left, i.left.continuous⟩) ∘ constantSectionsEquiv κ W := by
    funext x
    exact constantSectionsEquiv_map κ i x
  refine and_congr (imp_congr_right fun _ ↦ ?_) (imp_congr_right fun _ ↦ ?_)
  · rw [← (constantSectionsEquiv κ W').injective.of_comp_iff, hc, (constantSectionsEquiv κ W).injective_comp]
  · rw [← Function.Bijective.of_comp_iff' (constantSectionsEquiv κ W').bijective, hc,
      Function.Bijective.of_comp_iff _ (constantSectionsEquiv κ W).bijective]

include κ in
/-- Two constant sheaves with the same value have the same depth. -/
theorem hasEtaleDepth_iff_of_constantValue {A' : Sheaf T.smallEtaleTopology (Type u)} (κ' : ConstantValue A' E)
    (n : ℕ) : HasEtaleDepth V A n ↔ HasEtaleDepth V A' n :=
  (hasEtaleDepth_iff_locallyConstant κ n).trans (hasEtaleDepth_iff_locallyConstant κ' n).symm

end Constant

/-- The constant sheaf `E` has the same depth over an étale scheme. -/
theorem hasEtaleDepth_constSheaf_etale {n : ℕ} {E : Type u} (h : HasEtaleDepth V (constSheaf T E) n)
    {M : Scheme.{u}} (e : M ⟶ T) [Etale e] : HasEtaleDepth (e ⁻¹ᵁ V) (constSheaf M E) n := by
  obtain ⟨κ⟩ := nonempty_constantValue_constSheaf M E
  obtain ⟨κ'⟩ : Nonempty (ConstantValue ((etaleRestrict e).obj (constSheaf T E)) E) :=
    nonempty_constantValue (((etalePullbackConstantSheafIso e).app E).symm ≪≫ (etalePullbackIsoRestrict e).app _)
  exact (hasEtaleDepth_iff_of_constantValue κ' κ n).1 (h.etaleRestrict e)

/-- If `V` is dense and the constant sheaf `C` has depth `≥ 2`, so has every constant sheaf `E` with `E ⊆ C`. -/
theorem hasEtaleDepth_constantSheaf_of_injective {E C : Type u} {ι : E → C} (hι : Function.Injective ι)
    (hV : Dense (V : Set T)) (h : HasEtaleDepth V (constSheaf T C) 2) : HasEtaleDepth V (constSheaf T E) 2 := by
  obtain ⟨κ⟩ := nonempty_constantValue_constSheaf T E
  obtain ⟨κ'⟩ := nonempty_constantValue_constSheaf T C
  rw [hasEtaleDepth_iff_locallyConstant κ]
  rw [hasEtaleDepth_iff_locallyConstant κ'] at h
  intro W W' i hi
  have h₁ := (h i hi).2 le_rfl
  have hW : Etale (W.hom : W.left ⟶ T) := W.prop
  have hd : Dense (Set.range i.left) := by
    rw [hi.range_eq]
    exact hV.preimage (W.hom : W.left ⟶ T).isOpenMap
  have hinj : Function.Injective fun f : LocallyConstant W.left E ↦ f.comap ⟨i.left, i.left.continuous⟩ := by
    intro f f' hff
    refine LocallyConstant.ext fun w ↦ hι ?_
    have h₂ : (f.map ι) = (f'.map ι) := h₁.1 (LocallyConstant.ext fun w' ↦
      congrArg ι (congrArg (fun g : LocallyConstant W'.left E ↦ g w') hff))
    exact congrArg (fun g : LocallyConstant W.left C ↦ g w) h₂
  refine ⟨fun _ ↦ hinj, fun _ ↦ ⟨hinj, fun f ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := h₁.2 (f.map ι)
  have hgi (w' : W'.left) : g (i.left w') = ι (f w') := congrArg (fun k : LocallyConstant W'.left C ↦ k w') hg
  have hcl : IsClopen (g ⁻¹' Set.range ι) :=
    ⟨⟨g.isLocallyConstant (Set.range ι)ᶜ⟩, g.isLocallyConstant (Set.range ι)⟩
  have hr (w : W.left) : g w ∈ Set.range ι := by
    have h₂ : closure (Set.range i.left) ⊆ g ⁻¹' Set.range ι := hcl.1.closure_subset_iff.2 (by
      rintro _ ⟨w', rfl⟩
      exact ⟨f w', (hgi w').symm⟩)
    rw [hd.closure_eq] at h₂
    exact h₂ (Set.mem_univ w)
  choose F hF using hr
  have hFl : IsLocallyConstant F := IsLocallyConstant.desc F ι (by
    have : ι ∘ F = g := funext hF
    rw [this]
    exact g.isLocallyConstant) hι
  exact ⟨⟨F, hFl⟩, LocallyConstant.ext fun w' ↦ hι ((hF _).trans (hgi w'))⟩

/-- If the constant sheaves with finite values have étale `Y`-depth `≥ n`, where `n ≤ 2`, so have the locally constant
sheaves with finite values. -/
theorem hasEtaleDepth_of_isLocallyConstantFiniteSheaf {n : ℕ}
    (h : ∀ (E : Type u) [Finite E], HasEtaleDepth V (constSheaf T E) n)
    {F : Sheaf T.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F) : HasEtaleDepth V F n := by
  -- locally, the sheaf is constant
  have key (W : T.Etale) (w : W.left) : ∃ (Z : T.Etale) (p : Z ⟶ W), w ∈ Set.range p.left ∧
      (1 ≤ n → Function.Injective (F.obj.map (openPartι V Z).op)) ∧
      (2 ≤ n → Function.Bijective (F.obj.map (openPartι V Z).op)) := by
    obtain ⟨M, e, he, m, hm, E, hE, ⟨i⟩⟩ := hF (W.hom w)
    let N : T.Etale := Etale.mk e
    let c : W ⟶ Etale.top T := (Etale.isTerminalTop T).from W
    let d : N ⟶ Etale.top T := (Etale.isTerminalTop T).from N
    have hc : c.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    have hd : d.left = e := (Category.comp_id _).symm.trans (MorphismProperty.Over.w d)
    obtain ⟨Z, p, q, z, -, hp, -⟩ := Etale.exists_fibreProd_of_left_eq c d w m (by rw [hc, hd]; exact hm.symm)
    have hqe : q.left ≫ e = Z.hom := MorphismProperty.Over.w q
    have hZ : Etale Z.hom := Z.prop
    have hq : Etale q.left := by
      have h₁ : Etale (q.left ≫ e) := hqe ▸ hZ
      exact Etale.of_comp q.left e
    let Z' : M.Etale := Etale.mk q.left
    let iZ : (Etale.map e).obj Z' ≅ Z := MorphismProperty.Over.isoMk (Iso.refl _) (by
      refine (Category.id_comp _).trans ?_
      exact hqe.symm)
    have hdep : HasEtaleDepth (e ⁻¹ᵁ V) ((etaleRestrict e).obj F) n :=
      (hasEtaleDepth_constSheaf_etale (h E) e).of_iso (i.symm ≪≫ (etalePullbackIsoRestrict e).app F)
    let j := (Etale.map e).map (openPartι (e ⁻¹ᵁ V) Z')
    have hj : IsOpenPart V (j ≫ iZ.hom) := by
      have h₁ := isOpenPart_openPartι (e ⁻¹ᵁ V) Z'
      have h₂ : (j ≫ iZ.hom).left = (openPartι (e ⁻¹ᵁ V) Z').left := Category.comp_id _
      refine ⟨?_, ?_⟩
      · rw [h₂]
        exact h₁.isOpenImmersion
      · rw [h₂]
        refine h₁.range_eq.trans ?_
        ext z
        change e (q.left z) ∈ V ↔ Z.hom z ∈ V
        rw [← hqe, Scheme.Hom.comp_apply]
        exact Iff.rfl
    obtain ⟨ε, hε⟩ := (isOpenPart_openPartι V Z).exists_iso hj
    have h₁ := hdep (openPartι (e ⁻¹ᵁ V) Z') (isOpenPart_openPartι _ _)
    have hm : ⇑(ConcreteCategory.hom (F.obj.map (openPartι V Z).op)) =
        F.obj.map ε.hom.op ∘ F.obj.map j.op ∘ F.obj.map iZ.hom.op := by
      funext x
      rw [← hε, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      rfl
    have hb : Function.Bijective (F.obj.map ε.hom.op) :=
      (isIso_iff_bijective _).mp (inferInstanceAs (IsIso (F.obj.map ε.hom.op)))
    have hb' : Function.Bijective (F.obj.map iZ.hom.op) :=
      (isIso_iff_bijective _).mp (inferInstanceAs (IsIso (F.obj.map iZ.hom.op)))
    refine ⟨Z, p, ⟨z, hp⟩, ?_, ?_⟩
    · intro hn
      rw [hm]
      exact hb.1.comp ((h₁.1 hn).comp hb'.1)
    · intro hn
      rw [hm]
      exact hb.comp ((h₁.2 hn).comp hb')
  have hinj (hn : 1 ≤ n) (W : T.Etale) : Function.Injective ((toOpenSections V F.obj).app (op W)) := by
    intro x y hxy
    refine section_ext_of_local F fun w ↦ ?_
    obtain ⟨Z, p, hp, h₁, -⟩ := key W w
    refine ⟨Z, p, hp, h₁ hn ?_⟩
    have e (s : F.obj.obj (op W)) : F.obj.map (openPartι V Z).op (F.obj.map p.op s) =
        F.obj.map ((openPartFunctor V).map p).op (F.obj.map (openPartι V W).op s) :=
      NatTrans.naturality_apply (toOpenSections V F.obj) p.op s
    rw [e, e]
    exact congrArg _ hxy
  refine (hasEtaleDepth_iff V F n).2 fun W ↦ ⟨fun hn ↦ hinj hn W, fun hn ↦ ⟨hinj (one_le_two.trans hn) W, fun z ↦ ?_⟩⟩
  refine exists_app_eq_of_forall_exists (isSheaf_type F) (isSheaf_type_openSections V F) (toOpenSections V F.obj)
    (hinj (one_le_two.trans hn)) (W := W) z fun w ↦ ?_
  obtain ⟨Z, p, hp, -, h₁⟩ := key W w
  obtain ⟨x, hx⟩ := (h₁ hn).2 (F.obj.map ((openPartFunctor V).map p).op z)
  exact ⟨Z, p, x, hp, hx⟩

/-- A sheaf which has, near each point, a numbering by a finite set is locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_of_frames {F : Sheaf T.smallEtaleTopology (Type u)}
    (h : ∀ t : T, ∃ (N : T.Etale) (m : N.left) (K : Type u), N.hom m = t ∧ Finite K ∧
      Nonempty ((framePresheaf F K).obj (op N))) : IsLocallyConstantFiniteSheaf F := by
  intro t
  obtain ⟨N, m, K, hm, hK, ⟨s⟩⟩ := h t
  have hN : Etale N.hom := N.prop
  refine ⟨N.left, N.hom, hN, m, hm, K, hK, ?_⟩
  let G : Sheaf N.left.smallEtaleTopology (Type u) := (etaleRestrict N.hom).obj F
  -- the map of a scheme étale over `N` to `N`
  let a (M : N.left.Etale) : (Etale.map N.hom).obj M ⟶ N := MorphismProperty.Over.homMk M.hom rfl
  have ha {M M' : N.left.Etale} (b : M' ⟶ M) : (Etale.map N.hom).map b ≫ a M = a M' :=
    MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w b)
  let φ : (Functor.const N.left.Etaleᵒᵖ).obj K ⟶ G.obj :=
    { app M := ↾fun k ↦ F.obj.map (a M.unop).op (s.1 k)
      naturality M M' b := by
        ext k
        change F.obj.map (a M'.unop).op (s.1 k) =
          F.obj.map ((Etale.map N.hom).map b.unop).op (F.obj.map (a M.unop).op (s.1 k))
        rw [← Functor.map_comp_apply, ← op_comp, ha] }
  have h₁ : Presheaf.IsLocallyInjective N.left.smallEtaleTopology φ := by
    refine ⟨fun {M} x y hxy ↦ (mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    have : x = y := s.2.eq_of_map_eq (a M.unop) u hxy
    subst this
    exact ⟨M.unop, 𝟙 _, u, rfl, rfl⟩
  have h₂ : Presheaf.IsLocallySurjective N.left.smallEtaleTopology φ := by
    refine ⟨fun {M} g ↦ (mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V', b, i, ⟨v, hv⟩, hb⟩ := s.2.exists_local (a M) g u
    have hbM : b.left ≫ M.hom ≫ N.hom = V'.hom := MorphismProperty.Over.w b
    have hV' : Etale V'.hom := V'.prop
    have hbe : Etale (b.left ≫ M.hom) := by
      have h₃ : Etale ((b.left ≫ M.hom) ≫ N.hom) := by rw [Category.assoc, hbM]; exact hV'
      exact Etale.of_comp _ N.hom
    let M' : N.left.Etale := Etale.mk (b.left ≫ M.hom)
    let b' : M' ⟶ M := MorphismProperty.Over.homMk b.left rfl
    let iM : (Etale.map N.hom).obj M' ⟶ V' := MorphismProperty.Over.homMk (𝟙 _) (by
      refine (Category.id_comp _).trans ?_
      exact hbM.symm.trans (Category.assoc _ _ _).symm)
    have e₁ : iM ≫ b = (Etale.map N.hom).map b' := MorphismProperty.Over.Hom.ext (Category.id_comp _)
    refine ⟨M', b', v, ⟨i, ?_⟩, hv⟩
    change F.obj.map (a M').op (s.1 i) = F.obj.map ((Etale.map N.hom).map b').op g
    have h₃ := congrArg (F.obj.map iM.op) hb
    rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp, e₁, ← Category.assoc, e₁, ha] at h₃
    exact h₃.symm
  have hW : N.left.smallEtaleTopology.W φ := GrothendieckTopology.W_of_isLocallyBijective _ φ
  have h₃ : IsIso ((presheafToSheaf N.left.smallEtaleTopology (Type u)).map φ) := (GrothendieckTopology.W_iff _ φ).1 hW
  let e : (constantSheaf N.left.smallEtaleTopology (Type u)).obj K ≅ G :=
    asIso ((presheafToSheaf N.left.smallEtaleTopology (Type u)).map φ) ≪≫
      asIso ((sheafificationAdjunction N.left.smallEtaleTopology (Type u)).counit.app G)
  exact ⟨(etalePullbackIsoRestrict N.hom).app F ≪≫ e.symm⟩

end SGA.SGA2.ExposeXIV
