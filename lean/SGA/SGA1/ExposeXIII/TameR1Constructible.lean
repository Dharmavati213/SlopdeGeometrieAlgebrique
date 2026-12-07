/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameDirectImageConstructible
import SGA.SGA1.ExposeXIII.TameR1Sheaf

/-!
# SGA 1, Exposé XIII, 2.4 2): the sheaf `R¹_tame i_* F` is constructible

* `exists_isTameTorsor_nbhd`: a torsor with a section over the Kummer covering of a chart is tame.
* `exists_isGoodAt_tameR1Sheaf`: near each point of a part of a stratum, finitely many sections of `R¹_tame i_* F` represent each germ exactly once.
* `isEtaleLocallyConstructible_tameR1Sheaf`: XIII 2.4 2) for sheaves of groups, case b), over any base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etaleYoneda IsLocallyConstantFiniteSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Sections

/-- A good family of maps `D ⟶ G` gives a section through each point of `G ×_U D`. -/
lemma hasSections_of_isGoodAt {Z : Scheme.{u}} {G D : Z.Etale} {E : Type u} {y : E → (D ⟶ G)}
    (hy : ∀ p, IsGoodAt (A := (etaleYoneda Z).obj G) (V := D) y p) : HasSections (pullback.snd G.hom D.hom) := fun v ↦ by
  have hG : Etale G.hom := G.prop
  have hD : Etale D.hom := D.prop
  let N : Z.Etale := Scheme.Etale.mk (pullback.snd G.hom D.hom ≫ D.hom)
  let a : N ⟶ D := MorphismProperty.Over.homMk (pullback.snd G.hom D.hom) rfl
  let b : N ⟶ G := MorphismProperty.Over.homMk (pullback.fst G.hom D.hom) pullback.condition
  obtain ⟨e, N', c, ⟨w, hw⟩, hc⟩ := (hy (a.left v)).2 N a v b rfl
  have hc₀ : c ≫ b = (c ≫ a) ≫ y e := hc
  have hc' : c ≫ b = c ≫ a ≫ y e := hc₀.trans (Category.assoc _ _ _)
  have hye : (y e).left ≫ G.hom = 𝟙 _ ≫ D.hom := (MorphismProperty.Over.w (y e)).trans (Category.id_comp _).symm
  let t : D.left ⟶ pullback G.hom D.hom := pullback.lift (y e).left (𝟙 _) hye
  have ht : c.left ≫ pullback.snd G.hom D.hom ≫ t = c.left := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst]
      exact (congrArg (fun q : N' ⟶ G ↦ q.left) hc').symm
    · rw [Category.assoc, Category.assoc, pullback.lift_snd]
      exact congrArg (c.left ≫ ·) (Category.comp_id _)
  refine ⟨t, pullback.lift_snd _ _ _, pullback.snd G.hom D.hom v, ?_⟩
  rw [← hw]
  refine (Scheme.Hom.comp_apply (pullback.snd G.hom D.hom) t _).symm.trans ((Scheme.Hom.comp_apply c.left (pullback.snd G.hom D.hom ≫ t) w).symm.trans ?_)
  exact congr($ht w)

variable {X U : Scheme.{u}} {i : U ⟶ X} {V : U.Etale} {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)}
  {W₀ : X.Etale} (C : StratumChart i V (groupSheaf hF) W₀) {W : X.Etale} (b : W ⟶ W₀)

/-- A torsor with a section over `V ×_X W`: the elements of the chart give a good family of sections. -/
lemma StratumChart.isGoodAt_smul (P : R1Torsor i F W) (σ : P.obj.obj (op (coverObj i V W))) (p : (coverObj i V W).left) :
    IsGoodAt (A := P.toSheaf) (V := coverObj i V W) (fun s : C.S ↦
      (show (restrictGroup F (overProj i W)).obj (op (coverObj i V W)) from F.map (coverObjHom i V W ≫ (overCover i V).map b).op (C.gval s)) • σ) p := by
  let β := coverObjHom i V W ≫ (overCover i V).map b
  let G := restrictGroup F (overProj i W)
  -- the restriction of an element of the chart
  have hres {Z : (overEtale i W).Etale} (a : Z ⟶ coverObj i V W) (s : C.S) : P.obj.map a.op ((show G.obj (op (coverObj i V W)) from
      F.map β.op (C.gval s)) • σ) = (show G.obj (op Z) from F.map ((Scheme.Etale.map (overProj i W)).map a ≫ β).op (C.gval s)) • P.obj.map a.op σ := by
    rw [P.map_smul']
    refine congrArg (· • P.obj.map a.op σ) ?_
    exact (Functor.map_comp_apply F β.op ((Scheme.Etale.map (overProj i W)).map a).op (C.gval s)).symm
  refine ⟨fun s s' Z a z hz h ↦ ?_, fun Z a z y hz ↦ ?_⟩
  · have h₁ := (hres a s).symm.trans (h.trans (hres a s'))
    have h₂ := (P.existsUnique_smul' (P.obj.map a.op σ) _).unique rfl h₁.symm
    exact Subtype.ext (C.eq_of_map_eq s.2 s'.2 ((Scheme.Etale.map (overProj i W)).map a ≫ β) ⟨z⟩ h₂)
  · let d : F.obj (op ((Scheme.Etale.map (overProj i W)).obj Z)) := P.diff (P.obj.map a.op σ) y
    obtain ⟨s, Z', c, ⟨z', hz'⟩, hc⟩ := (C.goodS ((((Scheme.Etale.map (overProj i W)).map a) ≫ β).left z)).2 _
      ((Scheme.Etale.map (overProj i W)).map a ≫ β) z d rfl
    have hZ : Etale Z.hom := Z.prop
    have hce : Etale c.left := etale_left c
    let Z₁ : (overEtale i W).Etale := Scheme.Etale.mk (show Z'.left ⟶ overEtale i W from c.left ≫ Z.hom)
    let c₁ : Z₁ ⟶ Z := MorphismProperty.Over.homMk c.left rfl
    let j : (Scheme.Etale.map (overProj i W)).obj Z₁ ⟶ Z' := MorphismProperty.Over.homMk (𝟙 _) (by
      have h₁ : c.left ≫ Z.hom ≫ overProj i W = Z'.hom := MorphismProperty.Over.w c
      change 𝟙 _ ≫ Z'.hom = (c.left ≫ Z.hom) ≫ overProj i W
      rw [Category.id_comp, Category.assoc, h₁])
    have hj : j ≫ c = (Scheme.Etale.map (overProj i W)).map c₁ := MorphismProperty.Over.Hom.ext (Category.id_comp c.left)
    refine ⟨s, Z₁, c₁, ⟨z', hz'⟩, ?_⟩
    have h₁ : G.map c₁.op (P.diff (P.obj.map a.op σ) y) =
        (show G.obj (op Z₁) from F.map ((Scheme.Etale.map (overProj i W)).map (c₁ ≫ a) ≫ β).op (C.gval s)) := by
      have h₂ := congrArg (F.map j.op) hc
      have h₃ : F.map j.op (F.map c.op d) = G.map c₁.op (P.diff (P.obj.map a.op σ) y) := by
        rw [← Functor.map_comp_apply, ← op_comp, hj]
        rfl
      refine h₃.symm.trans (h₂.trans ?_)
      refine (Functor.map_comp_apply F _ _ _).symm.trans ?_
      refine congrArg (fun q : _ ⟶ (overCover i V).obj W₀ ↦ F.map q.op (C.gval s)) (show j ≫ c ≫ (Scheme.Etale.map (overProj i W)).map a ≫ β =
        (Scheme.Etale.map (overProj i W)).map (c₁ ≫ a) ≫ β from ?_)
      rw [CategoryTheory.Functor.map_comp, ← hj, Category.assoc, Category.assoc]
    refine Eq.trans ?_ (hres (c₁ ≫ a) s).symm
    change P.obj.map c₁.op y = _
    rw [← h₁, op_comp, Functor.map_comp_apply, ← P.map_smul', P.diff_smul]

end Sections

section Tame

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {I : Set ι}
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {e : ℕ} (he : IsUnit (e : Γ(X, ⊤)))

omit [Finite ι] in
/-- The map between the Kummer coverings of `W` and of `X`. -/
lemma exists_globalKummer_map {W : Scheme.{u}} (v : W ⟶ X) (n : I → ℕ) :
    ∃ m : globalKummer (pullbackFunctions v f) I n ⟶ globalKummer f I n, m ≫ globalKummerMap f I n = globalKummerMap (pullbackFunctions v f) I n ≫ v := by
  obtain ⟨l, hl⟩ := isPullback_specMap_kummerAlgebra v.appTop n fun j : I ↦ f j
  refine ⟨pullback.lift (globalKummerMap (pullbackFunctions v f) I n ≫ v) (pullback.snd W.toSpecΓ _ ≫ l) ?_, pullback.lift_fst _ _ _⟩
  rw [Category.assoc, Category.assoc, Scheme.toSpecΓ_naturality, hl.w]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ Spec.map v.appTop) pullback.condition

variable {W : X.Etale}

include hf in
/-- A covering `G` of `U ×_X W` which has sections over the Kummer covering is tame, over a neighbourhood of each point of `W`. -/
theorem exists_isTameOn_nbhd_of_hasSections {G : (overEtale i W).Etale} [IsFinite G.hom]
    (h : HasSections (pullback.snd G.hom (coverObj i (kummerCover I hi he) W).hom)) (w : W.left) :
    ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
      haveI : IsOpenImmersion (overBase i W') := inferInstanceAs (IsOpenImmersion (pullback.fst W'.hom i))
      IsTameOn (W'.hom ≫ p) (W'.hom ⁻¹' ⋃ j, X.zeroLocus {f j}) (overBase i W') ((etalePullback (overMap i a)).obj ((etaleYoneda _).obj G)) := by
  have hW : Etale W.hom := W.prop
  have hG : Etale G.hom := G.prop
  let V := kummerCover I hi he
  obtain ⟨O, hO, hwO, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : W.left.Opens)) (x := w) trivial
  let ε : Spec Γ(W.left, O) ⟶ W.left := hO.fromSpec
  let W' : X.Etale := Scheme.Etale.mk (ε ≫ W.hom)
  let a : W' ⟶ W := MorphismProperty.Over.homMk ε rfl
  have hi' : IsOpenImmersion (overBase i W') := inferInstanceAs (IsOpenImmersion (pullback.fst W'.hom i))
  let U₁ : (Spec Γ(W.left, O)).Opens := (overBase i W').opensRange
  let c : (U₁ : Scheme.{u}) ⟶ overEtale i W := (overBase i W').isoOpensRange.inv ≫ overMap i a
  have hc : c ≫ overBase i W = U₁.ι ≫ ε := by
    rw [Category.assoc, overMap_base, ← Category.assoc]
    exact congrArg (· ≫ ε) (Scheme.Hom.isoOpensRange_inv_comp (overBase i W'))
  let E : FEt (overEtale i W) := MorphismProperty.Over.mk ⊤ G.hom ⟨‹_›, hG⟩
  have hrange : Set.range (overBase i W) = (⨅ j, W.left.basicOpen (pullbackFunctions W.hom f j) : W.left.Opens) := range_nbhd hi W.hom
  have hiW : IsOpenImmersion (overBase i W) := inferInstanceAs (IsOpenImmersion (pullback.fst W.hom i))
  have key := isTamelyRamifiedCovering_of_hasSections_kummerOver (i := overBase i W) (hf.comp_etale W.hom) E (I := I) (fun _ ↦ e) ε c hc
    (fun z hz j ↦ by
      have h₁ : ε z ∈ Set.range (overBase i W) := by
        refine ⟨c ⟨z, hz⟩, ?_⟩
        rw [← Scheme.Hom.comp_apply, hc]
        rfl
      rw [hrange, Opens.coe_iInf, Set.mem_iInter] at h₁
      exact h₁ j)
    (fun _ ↦ by
      have h₁ := he.map (W.hom.appTop ≫ ε.appTop ≫ (Scheme.ΓSpecIso Γ(W.left, O)).hom).hom
      rwa [map_natCast] at h₁)
    (fun M _ b b' hb ↦ by
      obtain ⟨m, hm⟩ := exists_globalKummer_map (f := f) (I := I) W.hom (fun _ ↦ e)
      let q : Spec (.of M) ⟶ overEtale i W := b ≫ c
      obtain ⟨g₁, hg₁⟩ : ∃ g₁ : Spec (.of M) ⟶ globalKummer (pullbackFunctions W.hom f) I (fun _ ↦ e),
          g₁ ≫ globalKummerMap (pullbackFunctions W.hom f) I (fun _ ↦ e) = q ≫ overBase i W := by
        refine ⟨b' ≫ pullback.fst _ _, ?_⟩
        refine (Category.assoc _ _ _).trans ((congrArg (b' ≫ ·) pullback.condition).trans ?_)
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ overBase i W) hb)
      have hqc : overBase i W ≫ W.hom = overProj i W ≫ i := pullback.condition
      let g : Spec (.of M) ⟶ globalKummer f I fun _ ↦ e := g₁ ≫ m
      have hg : g ≫ globalKummerMap f I (fun _ ↦ e) = (q ≫ overProj i W) ≫ i := by
        refine (Category.assoc _ _ _).trans ((congrArg (g₁ ≫ ·) hm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom) hg₁).trans ?_)))
        exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hqc).trans (Category.assoc _ _ _).symm)
      let κ : Spec (.of M) ⟶ (coverObj i V W).left :=
        pullback.lift (q ≫ overBase i W) (pullback.lift g (q ≫ overProj i W) hg) (by
          change (q ≫ overBase i W) ≫ W.hom = pullback.lift g (q ≫ overProj i W) hg ≫ pullback.snd _ _ ≫ i
          rw [pullback.lift_snd_assoc]
          exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hqc).trans (Category.assoc _ _ _).symm))
      have hκ : κ ≫ (coverObj i V W).hom = b ≫ c := by
        refine pullback.hom_ext ?_ ?_
        · have h₁ : (coverObj i V W).hom ≫ pullback.fst W.hom i = pullback.fst W.hom (V.hom ≫ i) := pullback.lift_fst _ _ _
          rw [Category.assoc, h₁]
          exact pullback.lift_fst _ _ _
        · have h₁ : (coverObj i V W).hom ≫ pullback.snd W.hom i = pullback.snd W.hom (V.hom ≫ i) ≫ V.hom := pullback.lift_snd _ _ _
          rw [Category.assoc, h₁]
          exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
      exact h.pullback_snd_of_comp κ hκ)
  refine ⟨W', a, ?_, ?_⟩
  · change w ∈ Set.range ε
    rw [hO.range_fromSpec]
    exact hwO
  · refine IsTamelyRamifiedSheaf.of_iso ((Scheme.etalePullbackYonedaIso c G).symm ≪≫ ((Scheme.etalePullbackComp _ (overMap i a)).app _).symm) ?_
    refine IsTamelyRamifiedSheaf.congr (Category.assoc _ _ _).symm ?_ key
    exact congrArg (ε ⁻¹' ·) (preimage_iUnion_zeroLocus (f := f) W.hom).symm

include hf in
/-- A torsor with a section over the Kummer covering of a chart is tame, over a neighbourhood of each point. -/
theorem exists_isTameTorsor_nbhd {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)}
    (hA : IsLocallyConstantConstructible (groupSheaf hF)) (C : StratumChart i (kummerCover I hi he) (groupSheaf hF) W) (P : R1Torsor i F W)
    (hP : Nonempty (P.obj.obj (op (coverObj i (kummerCover I hi he) W)))) (w : W.left) : ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
      ∀ Q : R1Torsor i F W', IsRestriction a P Q → IsTameTorsor p (⋃ j, X.zeroLocus {f j}) Q := by
  obtain ⟨σ⟩ := hP
  let e₀ := overProj i W
  have hA' : IsLocallyConstantConstructible (groupSheaf (isSheaf_restrictGroup hF e₀)) :=
    (hA.etalePullback e₀).of_iso ((Scheme.etalePullbackIsoRestrict e₀).app _)
  have hPlc : IsLocallyConstantConstructible P.toSheaf := Scheme.isLocallyConstantFiniteSheaf_torsor (isSheaf_restrictGroup hF e₀) hA' P
  obtain ⟨G, hG, ⟨φ⟩⟩ := hPlc.exists_etaleYoneda_iso
  have hsec : HasSections (pullback.snd G.hom (coverObj i (kummerCover I hi he) W).hom) :=
    hasSections_of_isGoodAt fun p ↦ IsGoodAt.of_iso φ.symm (C.isGoodAt_smul (𝟙 W) P σ p)
  obtain ⟨W', a, ha, h⟩ := exists_isTameOn_nbhd_of_hasSections hf hi he hsec w
  refine ⟨W', a, ha, fun Q hQ ↦ ?_⟩
  have hi' : IsOpenImmersion (overBase i W') := inferInstanceAs (IsOpenImmersion (pullback.fst W'.hom i))
  obtain ⟨Θ, hΘ⟩ := hQ
  have HΘ : Θ.IsInverseImage := Scheme.isInverseImage_of_isEquivariant (G := restrictGroup F (overProj i W)) (G' := restrictGroup F (overProj i W'))
    (isInverseImage_r1SectionMap (f := i) a) (isGroupMap_r1SectionMap (f := i) a) hΘ
  exact IsTameOn.of_iso ((etalePullback (overMap i a)).mapIso φ ≪≫
    asIso (Scheme.IsInverseImageMap.toHom (A := P.toSheaf) (A' := Q.toSheaf) HΘ.isInverseImageMap)) h

end Tame

section Good

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {I : Set ι} (hI : I.Nonempty)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {e : ℕ} (he : IsUnit (e : Γ(X, ⊤))) (he0 : 0 < e)
  {N : ℕ} {T : Set X} (hTI : T ⊆ stratum f I)
  (hTe : ∀ x ∈ T, ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ X.basicOpen (d : Γ(X, ⊤)) → d ∣ e)
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
  (hA : IsLocallyConstantConstructible (groupSheaf hF)) (hAt : IsTameOn p (⋃ j, X.zeroLocus {f j}) i (groupSheaf hF))
  (hN : HasFibresLE (groupSheaf hF) N)

include hf hI hi he he0 hTI hTe hA hAt hN in
/-- Near each point of a part of a stratum, finitely many sections of `R¹_tame i_* F` represent each germ exactly once. -/
theorem exists_isGoodAt_tameR1Sheaf (hY : IsNormalCrossingsSupport p (⋃ j, X.zeroLocus {f j})) {x : X} (hx : x ∈ T) :
    ∃ (W₀ : X.Etale) (w₀ : W₀.left) (E : Type u) (_ : Finite E) (z : E → (tameR1Sheaf hY hF (i := i)).obj.obj (op W₀)),
      W₀.hom w₀ = x ∧ ∀ w : W₀.left, W₀.hom w ∈ T → IsGoodAt (A := tameR1Sheaf hY hF (i := i)) z w := by
  have hVs := surjective_kummerCover I hi he he0
  have hV₁ := quasiCompact_kummerCover I hi he he0
  have hV₂ := quasiSeparated_kummerCover I hi he he0
  have hT : IsConnectedAlong ((kummerCover I hi he).hom ≫ i) T := (isConnectedAlong_kummerCover hf hI hi he he0).mono hTI
  have hR := isDirectImageR1_directImageR1 i hF
  obtain ⟨W₁, w₁, hw₁, ⟨C₁⟩⟩ := exists_stratumChart_kummer hf hI hi he he0 hTI hTe hA hAt hN hx
  obtain ⟨W₀, a₀, C, ⟨w₀, hw₀⟩, hC⟩ := C₁.exists_isGroup hT w₁ (hw₁.symm ▸ hx)
  obtain ⟨E, hE, P, hP, hinj, hsurj⟩ := hC.exists_representatives hT hR
  have hPt (c : E) : directImageR1Class i hF W₀ (P c) ∈ (tameR1Subfunctor hY hF (i := i)).obj (op W₀) := fun w ↦ by
    obtain ⟨W', a, ha, h⟩ := exists_isTameTorsor_nbhd hf hi he hA C (P c) (hP c) w
    obtain ⟨Q, hQ⟩ := exists_isRestriction hF a (P c)
    exact ⟨W', a, Q, ha, h Q hQ, hR.map_eq a _ Q hQ⟩
  refine ⟨W₀, w₀, E, hE, fun c ↦ ⟨_, hPt c⟩, ?_, fun w hw ↦ ⟨fun c c' W b w' hwb h ↦ ?_, fun W b w' y hwb ↦ ?_⟩⟩
  · have h₁ : a₀.left ≫ W₁.hom = W₀.hom := MorphismProperty.Over.w a₀
    rw [← h₁]
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg W₁.hom hw₀).trans hw₁)
  all_goals
    have hwT : W.hom w' ∈ T := by
      have h₁ : b.left ≫ W₀.hom = W.hom := MorphismProperty.Over.w b
      rw [← h₁]
      exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg W₀.hom hwb) ▸ hw
  · exact hinj c c' W b w' hwT (congrArg Subtype.val h)
  · obtain ⟨W₂, a₂, P₂, ⟨w₂, hw₂⟩, hP₂, hy⟩ := y.2 w'
    have hwT₂ : W₂.hom w₂ ∈ T := by
      have h₁ : a₂.left ≫ W.hom = W₂.hom := MorphismProperty.Over.w a₂
      rw [← h₁]
      exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg W.hom hw₂) ▸ hwT
    obtain ⟨W₃, a₃, ⟨w₃, hw₃⟩, hsec⟩ := exists_section_of_isTameOn hf hI hi he he0 hTI hTe hF hA hN P₂ hP₂ w₂ hwT₂
    obtain ⟨Q, hQ⟩ := exists_isRestriction hF a₃ P₂
    have hwT₃ : W₃.hom w₃ ∈ T := by
      have h₁ : a₃.left ≫ W₂.hom = W₃.hom := MorphismProperty.Over.w a₃
      rw [← h₁]
      exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg W₂.hom hw₃) ▸ hwT₂
    obtain ⟨c, W₄, a₄, ⟨w₄, hw₄⟩, hc⟩ := hsurj W₃ (a₃ ≫ a₂ ≫ b) w₃ Q hwT₃ (hsec Q hQ)
    refine ⟨c, W₄, a₄ ≫ a₃ ≫ a₂, ⟨w₄, ?_⟩, Subtype.ext ?_⟩
    · refine (Scheme.Hom.comp_apply a₄.left (a₃ ≫ a₂).left w₄).trans ((congrArg (a₃ ≫ a₂).left hw₄).trans ?_)
      exact (Scheme.Hom.comp_apply a₃.left a₂.left w₃).trans ((congrArg a₂.left hw₃).trans hw₂)
    · have h₁ : (directImageR1 i hF).obj.map (a₃ ≫ a₂).op y.1 = directImageR1Class i hF W₃ Q := by
        rw [op_comp, Functor.map_comp_apply, hy, hR.map_eq a₃ P₂ Q hQ]
      change (directImageR1 i hF).obj.map (a₄ ≫ a₃ ≫ a₂).op y.1 = (directImageR1 i hF).obj.map ((a₄ ≫ a₃ ≫ a₂) ≫ b).op (directImageR1Class i hF W₀ (P c))
      rw [op_comp, Functor.map_comp_apply, h₁, hc]
      simp only [Category.assoc]

end Good

section Empty

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} (hYe : ∀ x, x ∉ Y) (hY : IsNormalCrossingsSupport p Y) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

/-- A torsor on `X` is trivial near each point. -/
lemma exists_section_nbhd_id {W : X.Etale} (P : R1Torsor (𝟙 X) F W) (w : W.left) : ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
    ∀ Q : R1Torsor (𝟙 X) F W', IsRestriction a P Q → Nonempty (Q.obj.obj (op (Scheme.Etale.top _))) := by
  have hW : Etale W.hom := W.prop
  have hiso : IsIso (overBase (𝟙 X) W) := inferInstanceAs (IsIso (pullback.fst W.hom (𝟙 X)))
  obtain ⟨u, hu⟩ : ∃ u, overBase (𝟙 X) W u = w := (asIso (overBase (𝟙 X) W)).hom.homeomorph.surjective w
  obtain ⟨Z, f, z, ⟨s⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top (overEtale (𝟙 X) W))) u
  have hZ : Etale Z.hom := Z.prop
  have hf : f.left = Z.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)
  have hb : Etale (overBase (𝟙 X) W) := inferInstance
  let v : Z.left ⟶ W.left := Z.hom ≫ overBase (𝟙 X) W
  let W' : X.Etale := etaleOver W v
  let a : W' ⟶ W := etaleOverHom W v
  refine ⟨W', a, ⟨z, ?_⟩, fun Q ⟨Θ, _⟩ ↦ ?_⟩
  · change (Z.hom ≫ overBase (𝟙 X) W) z = w
    rw [Scheme.Hom.comp_apply, ← hf, ← hu]
    exact congrArg (overBase (𝟙 X) W) hz
  · let k : overEtale (𝟙 X) W' ⟶ Z.left := overBase (𝟙 X) W'
    refine ⟨Θ.app (W := Z) (V := Scheme.Etale.top _) k ?_ s⟩
    change k ≫ Z.hom = 𝟙 _ ≫ overMap (𝟙 X) a
    rw [Category.id_comp, ← cancel_mono (overBase (𝟙 X) W), overMap_base]
    exact Category.assoc _ _ _

include hYe in
/-- If the divisor is empty, `R¹_tame` has exactly one section over each étale scheme, near each point. -/
theorem isLocallyConstantFiniteSheaf_tameR1Sheaf_of_empty : IsLocallyConstantFiniteSheaf (tameR1Sheaf hY hF (i := 𝟙 X)) := by
  have hR := isDirectImageR1_directImageR1 (𝟙 X) hF
  -- two classes are equal near each point
  have key {W : X.Etale} (z z' : (tameR1Sheaf hY hF (i := 𝟙 X)).obj.obj (op W)) (w : W.left) : ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
      (tameR1Sheaf hY hF (i := 𝟙 X)).obj.map a.op z = (tameR1Sheaf hY hF (i := 𝟙 X)).obj.map a.op z' := by
    obtain ⟨W₁, a₁, P, ⟨w₁, hw₁⟩, -, hP⟩ := z.2 w
    obtain ⟨W₂, a₂, Q, ⟨w₂, hw₂⟩, -, hQ⟩ := ((tameR1Sheaf hY hF (i := 𝟙 X)).obj.map a₁.op z').2 w₁
    obtain ⟨P₂, hP₂⟩ := exists_isRestriction hF a₂ P
    obtain ⟨W₃, a₃, ⟨w₃, hw₃⟩, h₃⟩ := exists_section_nbhd_id P₂ w₂
    obtain ⟨Q₃, hQ₃⟩ := exists_isRestriction hF a₃ Q
    obtain ⟨W₄, a₄, ⟨w₄, hw₄⟩, h₄⟩ := exists_section_nbhd_id Q₃ w₃
    obtain ⟨P₃, hP₃⟩ := exists_isRestriction hF a₃ P₂
    obtain ⟨P₄, hP₄⟩ := exists_isRestriction hF a₄ P₃
    obtain ⟨Q₄, hQ₄⟩ := exists_isRestriction hF a₄ Q₃
    obtain ⟨s⟩ := h₃ P₃ hP₃
    obtain ⟨s'⟩ := h₄ Q₄ hQ₄
    obtain ⟨Θ, -⟩ := id hP₄
    have hs : Nonempty (P₄.obj.obj (op (Scheme.Etale.top _))) := ⟨Θ.app (W := Scheme.Etale.top _) (V := Scheme.Etale.top _) (overMap (𝟙 X) a₄)
      ((Category.comp_id _).trans (Category.id_comp _).symm) s⟩
    have hG := isSheaf_restrictGroup hF (overProj (𝟙 X) W₄)
    obtain ⟨i₁⟩ := (Torsor.nonempty_iso_trivial_iff_of_isTerminal (hG := hG) (Scheme.Etale.isTerminalTop (overEtale (𝟙 X) W₄)) P₄).2 hs
    obtain ⟨i₂⟩ := (Torsor.nonempty_iso_trivial_iff_of_isTerminal (hG := hG) (Scheme.Etale.isTerminalTop (overEtale (𝟙 X) W₄)) Q₄).2 ⟨s'⟩
    refine ⟨W₄, a₄ ≫ a₃ ≫ a₂ ≫ a₁, ⟨w₄, ?_⟩, Subtype.ext ?_⟩
    · refine (Scheme.Hom.comp_apply a₄.left (a₃ ≫ a₂ ≫ a₁).left w₄).trans ((congrArg (a₃ ≫ a₂ ≫ a₁).left hw₄).trans ?_)
      refine (Scheme.Hom.comp_apply a₃.left (a₂ ≫ a₁).left w₃).trans ((congrArg (a₂ ≫ a₁).left hw₃).trans ?_)
      exact (Scheme.Hom.comp_apply a₂.left a₁.left w₂).trans ((congrArg a₁.left hw₂).trans hw₁)
    · change (directImageR1 (𝟙 X) hF).obj.map (a₄ ≫ a₃ ≫ a₂ ≫ a₁).op z.1 = (directImageR1 (𝟙 X) hF).obj.map (a₄ ≫ a₃ ≫ a₂ ≫ a₁).op z'.1
      have hQ' : (directImageR1 (𝟙 X) hF).obj.map a₂.op ((directImageR1 (𝟙 X) hF).obj.map a₁.op z'.1) = directImageR1Class (𝟙 X) hF W₂ Q := hQ
      have e₁ : (directImageR1 (𝟙 X) hF).obj.map (a₄ ≫ a₃ ≫ a₂ ≫ a₁).op z.1 = directImageR1Class (𝟙 X) hF W₄ P₄ := by
        rw [op_comp, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, Functor.map_comp_apply, hP, hR.map_eq a₂ P P₂ hP₂,
          hR.map_eq a₃ P₂ P₃ hP₃, hR.map_eq a₄ P₃ P₄ hP₄]
      have e₂ : (directImageR1 (𝟙 X) hF).obj.map (a₄ ≫ a₃ ≫ a₂ ≫ a₁).op z'.1 = directImageR1Class (𝟙 X) hF W₄ Q₄ := by
        rw [op_comp, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, Functor.map_comp_apply, hQ', hR.map_eq a₃ Q Q₃ hQ₃,
          hR.map_eq a₄ Q₃ Q₄ hQ₄]
      rw [e₁, e₂]
      exact hR.eq_of_iso (hF := hF) (i₁ ≪≫ i₂.symm)
  intro x
  let W := Scheme.Etale.top X
  let P : R1Torsor (𝟙 X) F W := Torsor.trivial _ _ (isSheaf_restrictGroup hF (overProj (𝟙 X) W))
  have hP : IsTameTorsor p Y P := isTameOn_of_forall_notMem (fun y hy ↦ hYe _ hy) _
  let z : PUnit.{u + 1} → (tameR1Sheaf hY hF (i := 𝟙 X)).obj.obj (op W) := fun _ ↦ tameR1SheafClass hY hF P hP
  obtain ⟨j⟩ := nonempty_iso_constantSheaf_of_forall_isGoodAt (A := tameR1Sheaf hY hF (i := 𝟙 X)) (x := z) (v := 𝟙 X) (V := W) (𝟙 W)
    fun y ↦ ⟨fun _ _ _ _ _ _ _ ↦ rfl, fun W' b w' y' _ ↦ by
      obtain ⟨W₂, a, ha, h⟩ := key y' ((tameR1Sheaf hY hF (i := 𝟙 X)).obj.map b.op (z ⟨⟩)) w'
      refine ⟨⟨⟩, W₂, a, ha, h.trans ?_⟩
      rw [← Functor.map_comp_apply, ← op_comp]⟩
  exact ⟨X, 𝟙 X, inferInstance, x, rfl, PUnit, inferInstance, ⟨j⟩⟩

end Empty

section Chart

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
  (hA : IsLocallyConstantConstructible (groupSheaf hF))

include hf hi hA in
/-- `R¹_tame i_* F` is locally constant along a part of a stratum: the case where `e` is invertible. -/
theorem isLocallyConstantFiniteSheaf_tameR1Sheaf_of_isUnit {Y : Set X} (hYf : Y = ⋃ j, X.zeroLocus {f j}) (hY : IsNormalCrossingsSupport p Y)
    (hAt : IsTameOn p Y i (groupSheaf hF)) {N : ℕ} (hN : HasFibresLE (groupSheaf hF) N) {I : Set ι} (hI : I.Nonempty) {e : ℕ}
    (he : IsUnit (e : Γ(X, ⊤))) (he0 : 0 < e) {T : Scheme.{u}} (t : T ⟶ X) (hTI : Set.range t ⊆ stratum f I)
    (hTe : ∀ x ∈ Set.range t, ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ X.basicOpen (d : Γ(X, ⊤)) → d ∣ e) :
    IsLocallyConstantFiniteSheaf ((etalePullback t).obj (tameR1Sheaf hY hF (i := i))) := by
  subst hYf
  refine isLocallyConstantFiniteSheaf_of_isGoodAt t fun z ↦ ?_
  obtain ⟨W₀, w₀, E, hE, y, hw₀, hy⟩ := exists_isGoodAt_tameR1Sheaf hf hI hi he he0 hTI hTe hF hA hAt hN hY (x := t z) ⟨z, rfl⟩
  exact ⟨W₀, w₀, E, hE, y, hw₀, hy⟩

include hf hi hA in
/-- `R¹_tame i_* F` is locally constant along a part of a stratum on which the same integers `d ≤ N` are invertible. -/
theorem isLocallyConstantFiniteSheaf_tameR1Sheaf_of_stratum {Y : Set X} (hYf : Y = ⋃ j, X.zeroLocus {f j}) (hY : IsNormalCrossingsSupport p Y)
    (hAt : IsTameOn p Y i (groupSheaf hF)) {N : ℕ} (hN : HasFibresLE (groupSheaf hF) N) {I : Set ι} {e : ℕ} (he0 : 0 < e) {T : Scheme.{u}} (t : T ⟶ X)
    (he : Set.range t ⊆ X.basicOpen (e : Γ(X, ⊤))) (hTI : Set.range t ⊆ stratum f I)
    (hTe : ∀ x ∈ Set.range t, ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ X.basicOpen (d : Γ(X, ⊤)) → d ∣ e) :
    IsLocallyConstantFiniteSheaf ((etalePullback t).obj (tameR1Sheaf hY hF (i := i))) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · -- the part lies in `U`
    have hr : Set.range t ⊆ Set.range i := fun x hx ↦ by
      rw [hi, Opens.coe_iInf, Set.mem_iInter]
      intro j
      by_contra hj
      refine (hTI hx j).1 ?_
      rw [Scheme.zeroLocus_singleton]
      exact hj
    let t₀ : T ⟶ U := IsOpenImmersion.lift i t hr
    have ht₀ : t₀ ≫ i = t := IsOpenImmersion.lift_fac i t hr
    have hsq : IsPullback (𝟙 U) (𝟙 U) i i := IsKernelPair.id_of_mono i
    obtain ⟨φ⟩ := nonempty_etalePullback_tameR1Sheaf_iso (i := i) (i' := 𝟙 U) hsq hF hY hA
    have hne : ∀ u, u ∉ i ⁻¹' Y := fun u hu ↦ by
      have h₁ : i u ∈ (⨅ j, X.basicOpen (f j) : X.Opens) := by
        rw [← SetLike.mem_coe, ← hi]
        exact ⟨u, rfl⟩
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter] at h₁
      rw [hYf] at hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hu
      rw [Scheme.zeroLocus_singleton] at hj
      exact hj (h₁ j)
    have hlc := isLocallyConstantFiniteSheaf_tameR1Sheaf_of_empty hne (hY.comp_etale i) (isSheaf_restrictGroup hF (𝟙 U))
    exact (hlc.etalePullback t₀).of_iso ((etalePullback t₀).mapIso φ.symm ≪≫ (Scheme.etalePullbackComp t₀ i).app _ ≪≫ eqToIso (by rw [ht₀]))
  · let O : X.Opens := X.basicOpen (e : Γ(X, ⊤))
    let v : (O : Scheme.{u}) ⟶ X := O.ι
    let i' : pullback v i ⟶ O := pullback.fst v i
    let h : pullback v i ⟶ U := pullback.snd v i
    have hi' := range_nbhd hi v
    have hf' : IsStrictNormalCrossings (v ≫ p) (pullbackFunctions v f) := hf.comp_etale v
    have hAt' := hAt.of_weaklyEtale hY hA v i' h pullback.condition.symm
    have hYf' : v ⁻¹' Y = ⋃ j, (O : Scheme.{u}).zeroLocus {pullbackFunctions v f j} := by rw [hYf, preimage_iUnion_zeroLocus]
    have heu : IsUnit (e : Γ((O : Scheme.{u}), ⊤)) := by
      have h₁ := isUnit_appTop_of_range_subset (i := v) (f := (e : Γ(X, ⊤))) (by rw [Scheme.Opens.range_ι])
      rwa [map_natCast] at h₁
    let t' : T ⟶ O := IsOpenImmersion.lift v t (by rw [Scheme.Opens.range_ι]; exact he)
    have ht' : t' ≫ v = t := IsOpenImmersion.lift_fac _ _ _
    have hv (z : T) : v (t' z) = t z := by rw [← Scheme.Hom.comp_apply, ht']
    have hTI' : Set.range t' ⊆ stratum (pullbackFunctions v f) I := by
      rintro _ ⟨z, rfl⟩ j
      exact mem_zeroLocus_iff_of_mem_stratum v (by rw [hv]; exact hTI ⟨z, rfl⟩) j
    have hTe' : ∀ x ∈ Set.range t', ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ (O : Scheme.{u}).basicOpen (d : Γ((O : Scheme.{u}), ⊤)) → d ∣ e := by
      rintro _ ⟨z, rfl⟩ d hd hdN hx
      refine hTe (t z) ⟨z, rfl⟩ d hd hdN ?_
      have h₁ : t' z ∈ v ⁻¹ᵁ X.basicOpen (d : Γ(X, ⊤)) := by
        rw [Scheme.preimage_basicOpen_top, map_natCast]
        exact hx
      rw [← hv]
      exact h₁
    have hsq : IsPullback h i' i v := (IsPullback.of_hasPullback v i).flip
    have hF' := isSheaf_restrictGroup hF h
    let j : (etalePullback h).obj (groupSheaf hF) ≅ groupSheaf hF' := (Scheme.etalePullbackIsoRestrict h).app _
    have hlc := isLocallyConstantFiniteSheaf_tameR1Sheaf_of_isUnit hf' hi' hF' ((hA.etalePullback h).of_iso j) hYf' (hY.comp_etale v) (hAt'.of_iso j)
      ((hN.etalePullback h).of_iso j) hI heu he0 t' hTI' hTe'
    obtain ⟨φ⟩ := nonempty_etalePullback_tameR1Sheaf_iso hsq hF hY hA
    exact hlc.of_iso ((etalePullback t').mapIso φ.symm ≪≫ (Scheme.etalePullbackComp t' v).app _ ≪≫ eqToIso (by rw [ht']))

include hf hi hA in
/-- **XIII 2.4 2) for sheaves of groups, on a chart.** -/
theorem isConstructibleSheaf_tameR1Sheaf [IsAffine X] {Y : Set X} (hYf : Y = ⋃ j, X.zeroLocus {f j}) (hY : IsNormalCrossingsSupport p Y)
    (hAt : IsTameOn p Y i (groupSheaf hF)) : IsConstructibleSheaf (tameR1Sheaf hY hF (i := i)) := by
  have hiq := quasiCompact_of_range_eq hi
  have hU : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨N, hN⟩ := exists_hasFibresLE hA
  refine isConstructibleSheaf_of_strata (strataFunctions f N) fun M T t ht hr ↦ ?_
  refine isLocallyConstantFiniteSheaf_tameR1Sheaf_of_stratum hf hi hF hA hYf hY hAt hN (I := strataIndices M) (strataLevel_pos M) t ?_ ?_ ?_
  · rw [hr]
    exact unitStratum_subset_basicOpen_strataLevel M
  · rw [hr]
    exact unitStratum_subset_stratum M
  · intro x hx d hd hdN h
    rw [hr] at hx
    exact dvd_strataLevel hx hd hdN h

end Chart

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- **XIII 2.4 2), for sheaves of groups, case b)**: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` a
sheaf of groups on `U`, locally constant with finite values, and tamely ramified along `Y` relative to `S`. Then the sheaf `R¹_tame i_* F` is constructible
(locally for the étale topology of `X`, see `isEtaleLocallyConstructible_pushforward_of_isTamelyRamifiedSheaf`). `S` is any scheme.

SGA writes the fibre as `H¹(K, C)`, where `C` is the fibre of `F` over the tame universal covering, `L` is the set of primes that divide the order of `C`,
and `K` is the part of the tame group at the primes of `L`. The exercise that SGA quotes gives `H¹(K, C^N)`, where `N` is the part at the other primes.
The two sets can be different: `N` need not act trivially on `C`. The theorem is not affected. -/
theorem isEtaleLocallyConstructible_tameR1Sheaf (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    (hFl : IsLocallyConstantConstructible (groupSheaf hF)) (hFt : IsTamelyRamifiedSheaf p Y U (groupSheaf hF)) :
    IsEtaleLocallyConstructible (tameR1Sheaf hY hF (i := U.ι)) := fun x ↦ by
  obtain ⟨W, e, he, hW, ι, hι, f, hx, hf, hYe⟩ := hY.exists_affine_chart x
  let i : pullback e U.ι ⟶ W := pullback.fst e U.ι
  let h : pullback e U.ι ⟶ U := pullback.snd e U.ι
  have hi := range_pullback_fst_of_chart hU e hYe
  have hAt := (isTameOn_ι hY hFl hFt).of_weaklyEtale hY hFl e i h pullback.condition.symm
  have hsq : IsPullback h i U.ι e := (IsPullback.of_hasPullback e U.ι).flip
  have hF' := isSheaf_restrictGroup hF h
  let j : (etalePullback h).obj (groupSheaf hF) ≅ groupSheaf hF' := (Scheme.etalePullbackIsoRestrict h).app _
  obtain ⟨φ⟩ := nonempty_etalePullback_tameR1Sheaf_iso hsq hF hY hFl
  exact ⟨W, e, he, hx, (isConstructibleSheaf_tameR1Sheaf hf hi hF' ((hFl.etalePullback h).of_iso j) hYe (hY.comp_etale e) (hAt.of_iso j)).of_iso φ.symm⟩

end Main

end SGA.SGA1.ExposeXIII
