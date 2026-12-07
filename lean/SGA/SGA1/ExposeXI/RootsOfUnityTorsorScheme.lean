/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MainstreamRepresentability
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.TorsorUnderConstantSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.SchemeTorsorRootsOfUnity

/-!
# Torsors under `μ_n` on the small étale site are schemes

Let `X` be a scheme over a field which contains a primitive `n`-th root of unity `ζ`. A torsor `F`
under the sheaf `μ_n` on the small étale site of `X` is represented by a finite étale `X`-scheme `T`,
and multiplication by `ζ ^ a` gives automorphisms `τ a` of `T` which make `T` a torsor under the
group `ℤ/n` (`exists_scheme_of_torsor`). This is the converse of `Stacks.Kummer.schemeTorsor`, which
makes a torsor under `μ_n` out of such a scheme.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Cohomology.Torsors Stacks.Kummer

noncomputable section

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k] [DecidableEq k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {n : ℕ}
  [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n)

/-- The constant section `ζ ^ a` of `μ_n` over an étale `X`-scheme. -/
def rootSection (U : X.Etaleᵒᵖ) (a : ZMod n) :
    (abelianSheafAsGroupSheaf (rootsOfUnitySheaf.{u, 0} X n)).presheaf.obj U :=
  (exists_sectionRootVal_eq f hζ U a).choose

omit [DecidableEq k] in
lemma sectionRootVal_rootSection (U : X.Etaleᵒᵖ) (a : ZMod n) :
    sectionRootVal U (rootSection f hζ U a) = baseRingMap f U.unop.hom (ζ ^ a.val) :=
  (exists_sectionRootVal_eq f hζ U a).choose_spec

omit [NeZero n] in
lemma eq_of_sectionRootVal_eq {U : X.Etaleᵒᵖ}
    {m m' : (abelianSheafAsGroupSheaf (rootsOfUnitySheaf.{u, 0} X n)).presheaf.obj U}
    (h : sectionRootVal U m = sectionRootVal U m') : m = m' :=
  (sectionRoot_bijective U).1 (Subtype.ext (Units.ext h))

omit [DecidableEq k] in
lemma map_rootSection {U V : X.Etaleᵒᵖ} (g : U ⟶ V) (a : ZMod n) :
    (abelianSheafAsGroupSheaf (rootsOfUnitySheaf.{u, 0} X n)).presheaf.map g
      (rootSection f hζ U a) = rootSection f hζ V a := by
  apply eq_of_sectionRootVal_eq
  rw [sectionRootVal_map, sectionRootVal_rootSection, sectionRootVal_rootSection]
  rw [baseRingMap_comp_apply]
  congr 2
  exact MorphismProperty.Over.w g.unop

omit [DecidableEq k] in
lemma rootSection_zero (U : X.Etaleᵒᵖ) : rootSection f hζ U (0 : ZMod n) = 1 := by
  apply eq_of_sectionRootVal_eq
  rw [sectionRootVal_rootSection, sectionRootVal_one, ZMod.val_zero, pow_zero, map_one]

omit [DecidableEq k] in
lemma rootSection_add (U : X.Etaleᵒᵖ) (a b : ZMod n) :
    rootSection f hζ U (a + b) = rootSection f hζ U a * rootSection f hζ U b := by
  apply eq_of_sectionRootVal_eq
  rw [sectionRootVal_mul, sectionRootVal_rootSection, sectionRootVal_rootSection,
    sectionRootVal_rootSection, pow_val_add hζ, map_mul]

include f hζ in
omit [DecidableEq k] in
/-- A torsor under `μ_n` is represented by a finite étale scheme. -/
theorem exists_isFinite_iso_uliftYoneda_of_torsor
    (F : AbelianTorsor (rootsOfUnitySheaf.{u, 0} X n)) :
    ∃ V : X.Etale, IsFinite V.hom ∧
      Nonempty (F.1.presheaf ≅ uliftYoneda.{u + 1}.obj V) := by
  let e := rootsOfUnityConstantIso f hζ (NeZero.ne n)
  let M : AddCommGrpCat.{u + 1} := .of (ULift.{u + 1} (ZMod n))
  have : Finite M := inferInstanceAs (Finite (ULift.{u + 1} (ZMod n)))
  let H := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj M
  let e' : H ≅ rootsOfUnitySheaf.{u, 0} X n := e
  let ψ (U : X.Etaleᵒᵖ) : (abelianSheafAsGroupSheaf H).presheaf.obj U ≃*
      (abelianSheafAsGroupSheaf (rootsOfUnitySheaf.{u, 0} X n)).presheaf.obj U :=
    AddEquiv.toMultiplicative (((sheafToPresheaf _ _).mapIso e').app U).addCommGroupIsoToAddEquiv
  have hψ {U V : X.Etaleᵒᵖ} (g : U ⟶ V) (x : (abelianSheafAsGroupSheaf H).presheaf.obj U) :
      ψ V ((abelianSheafAsGroupSheaf H).presheaf.map g x) =
        (abelianSheafAsGroupSheaf (rootsOfUnitySheaf.{u, 0} X n)).presheaf.map g (ψ U x) :=
    NatTrans.naturality_apply e'.hom.hom g x
  let F' : AbelianTorsor H :=
    ⟨{  presheaf := F.1.presheaf
        isSheaf := F.1.isSheaf
        act U g x := F.1.act U (ψ U g) x
        one_act U x := by rw [map_one, F.1.one_act]
        mul_act U g h x := by rw [map_mul, F.1.mul_act]
        naturality f g s := by rw [F.1.naturality, hψ]
        simplyTransitive U hne s x := by
          obtain ⟨g, hg, hu⟩ := F.1.simplyTransitive U hne s x
          refine ⟨(ψ U).symm g, ?_, fun g' hg' ↦
            (ψ U).injective ((hu _ hg').trans ((ψ U).apply_symm_apply g).symm)⟩
          change F.1.act U (ψ U ((ψ U).symm g)) s = x
          rw [MulEquiv.apply_symm_apply]
          exact hg }, F.2⟩
  have : EssentiallySmall.{u + 1} X.Etale := essentiallySmallSelf.{u + 1, u, u + 1} _
  have : X.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  have := isFiniteLocallyConstant_abelianTorsor_constantSheaf X.smallEtaleTopology M F'
  obtain ⟨V, hV, ⟨i⟩⟩ :=
    Stacks.EtaleCohomology.exists_isFinite_iso_uliftYoneda_of_isFiniteLocallyConstant
      (⟨F'.1.presheaf, F'.1.isSheaf⟩ : Sheaf X.smallEtaleTopology (Type (u + 1)))
  exact ⟨V, hV, ⟨(sheafToPresheaf _ _).mapIso i⟩⟩

/-- The open subscheme on which two morphisms over `S` to an étale `S`-scheme agree. -/
lemma exists_equalizer {T T' S : Scheme.{u}} (p : T' ⟶ S) [Etale p] (α β : T ⟶ T')
    (h : α ≫ p = β ≫ p) : ∃ (E : Scheme.{u}) (i : E ⟶ T), IsOpenImmersion i ∧ i ≫ α = i ≫ β ∧
      ∀ ⦃W : Scheme.{u}⦄ (s : W ⟶ T), s ≫ α = s ≫ β → Nonempty (W ⟶ E) := by
  let δ : T ⟶ pullback p p := pullback.lift α β h
  have hc := pullback.condition (f := δ) (g := pullback.diagonal p)
  refine ⟨pullback δ (pullback.diagonal p), pullback.fst _ _, inferInstance, ?_, fun W s hs ↦ ?_⟩
  · have h1 : pullback.fst δ (pullback.diagonal p) ≫ α = pullback.snd _ _ := by
      rw [← pullback.lift_fst α β h, ← Category.assoc, hc, Category.assoc, pullback.diagonal_fst,
        Category.comp_id]
    have h2 : pullback.fst δ (pullback.diagonal p) ≫ β = pullback.snd _ _ := by
      rw [← pullback.lift_snd α β h, ← Category.assoc, hc, Category.assoc, pullback.diagonal_snd,
        Category.comp_id]
    exact h1.trans h2.symm
  · exact ⟨pullback.lift s (s ≫ α) (by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
          Category.comp_id]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
          Category.comp_id, hs])⟩

section Translations

variable (F : AbelianTorsor (rootsOfUnitySheaf.{u, 0} X n)) {V : X.Etale}
  (e : F.1.presheaf ≅ uliftYoneda.{u + 1}.obj V)

/-- The section of `F` given by a point of the representing scheme. -/
def torsorSection {U : X.Etale} (σ : U ⟶ V) : F.1.presheaf.obj (op U) :=
  e.inv.app (op U) (ULift.up σ)

/-- The point of the representing scheme given by a section of `F`. -/
def torsorPoint {U : X.Etale} (t : F.1.presheaf.obj (op U)) : U ⟶ V :=
  (e.hom.app (op U) t).down

omit [NeZero n] in
lemma torsorPoint_torsorSection {U : X.Etale} (σ : U ⟶ V) :
    torsorPoint F e (torsorSection F e σ) = σ := by
  let x : (uliftYoneda.{u + 1}.obj V).obj (op U) := ULift.up σ
  have hx : e.hom.app (op U) (e.inv.app (op U) x) = x :=
    ConcreteCategory.congr_hom (e.inv_hom_id_app (op U)) x
  exact congrArg ULift.down hx

omit [NeZero n] in
lemma torsorSection_torsorPoint {U : X.Etale} (t : F.1.presheaf.obj (op U)) :
    torsorSection F e (torsorPoint F e t) = t := by
  exact ConcreteCategory.congr_hom (e.hom_inv_id_app (op U)) t

omit [NeZero n] in
lemma torsorSection_comp {U W : X.Etale} (g : W ⟶ U) (σ : U ⟶ V) :
    torsorSection F e (g ≫ σ) = F.1.presheaf.map g.op (torsorSection F e σ) :=
  let x : (uliftYoneda.{u + 1}.obj V).obj (op U) := ULift.up σ
  NatTrans.naturality_apply e.inv g.op x

omit [NeZero n] in
lemma torsorPoint_map {U W : X.Etale} (g : W ⟶ U) (t : F.1.presheaf.obj (op U)) :
    torsorPoint F e (F.1.presheaf.map g.op t) = g ≫ torsorPoint F e t :=
  congrArg ULift.down (NatTrans.naturality_apply e.hom g.op t)

/-- Multiplication by `ζ ^ a` on the scheme which represents `F`. -/
def torsorTranslation (a : ZMod n) : V ⟶ V :=
  torsorPoint F e (F.1.act _ (rootSection f hζ (op V) a) (torsorSection F e (𝟙 V)))

omit [DecidableEq k] in
lemma torsorPoint_act {U : X.Etale} (a : ZMod n) (t : F.1.presheaf.obj (op U)) :
    torsorPoint F e (F.1.act _ (rootSection f hζ (op U) a) t) =
      torsorPoint F e t ≫ torsorTranslation f hζ F e a := by
  rw [torsorTranslation, ← torsorPoint_map, F.1.naturality, map_rootSection,
    ← torsorSection_comp, Category.comp_id, torsorSection_torsorPoint]

omit [DecidableEq k] in
lemma act_torsorSection {U : X.Etale} (a : ZMod n) (σ : U ⟶ V) :
    F.1.act _ (rootSection f hζ (op U) a) (torsorSection F e σ) =
      torsorSection F e (σ ≫ torsorTranslation f hζ F e a) := by
  rw [← torsorSection_torsorPoint F e (F.1.act _ _ _), torsorPoint_act,
    torsorPoint_torsorSection]

omit [DecidableEq k] in
lemma torsorTranslation_zero : torsorTranslation f hζ F e 0 = 𝟙 V := by
  rw [torsorTranslation, rootSection_zero, F.1.one_act, torsorPoint_torsorSection]

omit [DecidableEq k] in
lemma torsorTranslation_add (a b : ZMod n) :
    torsorTranslation f hζ F e (a + b) =
      torsorTranslation f hζ F e a ≫ torsorTranslation f hζ F e b := by
  rw [torsorTranslation, add_comm a b, rootSection_add, F.1.mul_act, torsorPoint_act,
    torsorPoint_act, torsorPoint_torsorSection, Category.id_comp]

omit [NeZero n] [DecidableEq k] in
lemma torsorSection_injective {U : X.Etale} {σ σ' : U ⟶ V}
    (h : torsorSection F e σ = torsorSection F e σ') : σ = σ' := by
  rw [← torsorPoint_torsorSection F e σ, h, torsorPoint_torsorSection]

omit [DecidableEq k] in
/-- The translations of the scheme which represents a torsor act freely. -/
theorem isFreeTranslation_torsorTranslation :
    IsFreeTranslation fun a ↦ (torsorTranslation f hζ F e a).left := by
  intro W s a b hab h
  by_contra hW
  rw [not_isEmpty_iff] at hW
  have hV : Etale V.hom := V.prop
  obtain ⟨E, i, hi, hij, hl⟩ := exists_equalizer V.hom (torsorTranslation f hζ F e a).left
    (torsorTranslation f hζ F e b).left
    ((MorphismProperty.Over.w _).trans (MorphismProperty.Over.w _).symm)
  obtain ⟨l⟩ := hl s h
  let U : X.Etale := Scheme.Etale.mk (i ≫ V.hom)
  let j : U ⟶ V := MorphismProperty.Over.homMk i rfl
  have hj : j ≫ torsorTranslation f hζ F e a = j ≫ torsorTranslation f hζ F e b :=
    MorphismProperty.Over.Hom.ext hij
  have hE : Nonempty U.left := hW.map l
  have hΓ : Nontrivial Γ((𝟭 Scheme).obj U.left, ⊤) :=
    have : Nonempty (⊤ : U.left.Opens) := hE.map fun x ↦ ⟨x, trivial⟩
    inferInstanceAs (Nontrivial Γ(U.left, ⊤))
  obtain ⟨g, -, hg⟩ := F.1.simplyTransitive (op U) ⟨torsorSection F e j⟩ (torsorSection F e j)
    (torsorSection F e (j ≫ torsorTranslation f hζ F e a))
  have hroot : rootSection f hζ (op U) a = rootSection f hζ (op U) b :=
    (hg _ (act_torsorSection f hζ F e a j)).trans
      (hg _ ((act_torsorSection f hζ F e b j).trans (by rw [hj]))).symm
  have hval := congrArg (sectionRootVal (op U)) hroot
  rw [sectionRootVal_rootSection, sectionRootVal_rootSection] at hval
  exact hab (pow_val_injective hζ ((baseRingMap f U.hom).injective hval))

/-- The translations of the scheme which represents a torsor are locally transitive. -/
theorem isLocallyTransitive_torsorTranslation :
    IsLocallyTransitive (fun a ↦ (torsorTranslation f hζ F e a).left) V.hom := by
  intro W s t hst
  have hV : Etale V.hom := V.prop
  let U : X.Etale := Scheme.Etale.mk (pullback.fst V.hom V.hom ≫ V.hom)
  let p₁ : U ⟶ V := MorphismProperty.Over.homMk (pullback.fst V.hom V.hom) rfl
  let p₂ : U ⟶ V := MorphismProperty.Over.homMk (pullback.snd V.hom V.hom)
    pullback.condition.symm
  obtain ⟨m, hm, -⟩ := F.1.simplyTransitive (op U) ⟨torsorSection F e p₁⟩ (torsorSection F e p₁)
    (torsorSection F e p₂)
  let x := sectionRootVal (op U) m
  have hx : x ^ n = 1 := sectionRootVal_pow (op U) m
  let O (a : ZMod n) : U.left.Opens := piece f ζ U.hom x a
  have hO (a : ZMod n) : (O a).ι ≫ pullback.snd V.hom V.hom =
      (O a).ι ≫ pullback.fst V.hom V.hom ≫ (torsorTranslation f hζ F e a).left := by
    let Oa : X.Etale := Scheme.Etale.mk ((O a).ι ≫ U.hom)
    let j : Oa ⟶ U := MorphismProperty.Over.homMk (O a).ι rfl
    have hma : (abelianSheafAsGroupSheaf (rootsOfUnitySheaf.{u, 0} X n)).presheaf.map j.op m =
        rootSection f hζ (op Oa) a := by
      apply eq_of_sectionRootVal_eq
      rw [sectionRootVal_map, sectionRootVal_rootSection]
      exact appTop_ι_piece f hζ U.hom x hx a
    have h1 := F.1.naturality j.op m (torsorSection F e p₁)
    rw [hm, hma, ← torsorSection_comp, ← torsorSection_comp, act_torsorSection] at h1
    have h2 := torsorSection_injective F e h1
    have h3 := congrArg (fun φ ↦ φ.left) h2
    exact h3.trans (Category.assoc _ _ _)
  let l : W ⟶ pullback V.hom V.hom := pullback.lift s t hst
  refine ⟨fun a ↦ l ⁻¹ᵁ O a, ?_, fun a ↦ ?_⟩
  · have hc := isOpenCover_piece f hζ U.hom x
    refine top_le_iff.1 fun w _ ↦ ?_
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1
      ((top_le_iff.2 hc) (TopologicalSpace.Opens.mem_top (l w)))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨a, ha⟩
  · let O' : (pullback V.hom V.hom).Opens := O a
    have hO' : O'.ι ≫ pullback.snd V.hom V.hom =
      O'.ι ≫ pullback.fst V.hom V.hom ≫ (torsorTranslation f hζ F e a).left := hO a
    have h1 : (l ⁻¹ᵁ O').ι ≫ l = (l ∣_ O') ≫ O'.ι := (morphismRestrict_ι l O').symm
    have ht : l ≫ pullback.snd V.hom V.hom = t := pullback.lift_snd _ _ _
    have hs : l ≫ pullback.fst V.hom V.hom = s := pullback.lift_fst _ _ _
    change (l ⁻¹ᵁ O').ι ≫ t = (l ⁻¹ᵁ O').ι ≫ s ≫ (torsorTranslation f hζ F e a).left
    rw [← ht, reassoc_of% h1, hO', ← reassoc_of% h1, reassoc_of% hs]

omit [DecidableEq k] in
lemma torsorTranslation_left_comp (a : ZMod n) :
    (torsorTranslation f hζ F e a).left ≫ V.hom = V.hom :=
  MorphismProperty.Over.w _

/-- A torsor under `μ_n` is the torsor of sections of the scheme which represents it. -/
theorem isIsomorphic_schemeTorsor [Etale V.hom] [Surjective V.hom] :
    F.IsIsomorphic (schemeTorsor f hζ V.hom (fun a ↦ (torsorTranslation f hζ F e a).left)
      (torsorTranslation_left_comp f hζ F e)
      (by rw [torsorTranslation_zero]; rfl)
      (fun a b ↦ by rw [torsorTranslation_add]; rfl)
      (isFreeTranslation_torsorTranslation f hζ F e)
      (isLocallyTransitive_torsorTranslation f hζ F e)) := by
  refine ⟨{ hom := e.hom, map_act := fun U m t ↦ ?_ }, (inferInstance : IsIso e.hom)⟩
  refine ULift.ext _ _ (MorphismProperty.Over.Hom.ext ?_)
  let x := sectionRootVal U m
  have hx : x ^ n = 1 := sectionRootVal_pow U m
  change (torsorPoint F e (U := U.unop) (F.1.act U m t)).left =
    rootSMul f hζ (fun a ↦ (torsorTranslation f hζ F e a).left) U.unop.hom x hx
      (torsorPoint F e (U := U.unop) t).left
  refine piece_hom_ext f hζ U.unop.hom x _ _ fun a ↦ ?_
  rw [ι_rootSMul]
  let Oa : X.Etale := Scheme.Etale.mk ((piece f ζ U.unop.hom x a).ι ≫ U.unop.hom)
  let j : Oa ⟶ U.unop := MorphismProperty.Over.homMk (piece f ζ U.unop.hom x a).ι rfl
  have hma : (abelianSheafAsGroupSheaf (rootsOfUnitySheaf.{u, 0} X n)).presheaf.map j.op m =
      rootSection f hζ (op Oa) a := by
    apply eq_of_sectionRootVal_eq
    rw [sectionRootVal_map, sectionRootVal_rootSection]
    exact appTop_ι_piece f hζ U.unop.hom x hx a
  have h1 := torsorPoint_map F e j (F.1.act U m t)
  rw [F.1.naturality, hma, torsorPoint_act, torsorPoint_map] at h1
  have h2 := congrArg (fun φ ↦ φ.left) h1
  exact h2.symm.trans (Category.assoc _ _ _)

end Translations

end SGA.SGA1.ExposeXI
