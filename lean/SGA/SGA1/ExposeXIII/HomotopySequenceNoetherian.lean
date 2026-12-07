/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceSemidirect
import SGA.SGA1.ExposeXIII.SpecializationFiniteStalks
import SGA.SGA1.ExposeXIII.TameHomSheaf

/-!
# SGA 1, Exposé XIII, 4.1–4.3 and 4.7 over a locally noetherian base

Let `S` be connected and locally noetherian, and `f : X ⟶ S` a `0`-acyclic morphism with a section `o`.

* `finite_fibres_pushforward_of_section`: the direct image of a locally constant sheaf with finite values has finite fibres, because it is contained in the
  inverse image of the sheaf by the section.
* `isProLExact_of_section_of_isLocallyNoetherian`: XIII 4.1 for a locally noetherian base and a morphism with a section. No direct image has to be
  constructible. This is the form used in XIII 4.7.
* `isProLShortExact_of_section_of_isLocallyNoetherian`: XIII 4.3 for a locally noetherian base. It is only asked that the fibres of `R¹f_* C` are finite.
  This is the form used in XIII 4.7.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etalePushforward etalePullback etaleYoneda locConstConstantGroup
  etaleAgreementLocus ConstantValue)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Agree

variable {T : Scheme.{u}} {F : Sheaf T.smallEtaleTopology (Type u)}

/-- Two sections of a constant sheaf have the same value at a point if and only if they agree near the point. -/
lemma val_eq_val_iff {E : Type u} (κ : ConstantValue F E) {W : T.Etale} (y y' : F.obj.obj (op W)) (w : W.left) :
    κ.val y w = κ.val y' w ↔ w ∈ etaleAgreementLocus F y y' := by
  constructor
  · intro h
    obtain ⟨V, a, ⟨x, hx⟩, hV⟩ := κ.val_spec y w
    obtain ⟨V', a', ⟨x', hx'⟩, hV'⟩ := κ.val_spec y' w
    obtain ⟨N, q, q', n, hq, hn, hn'⟩ := Scheme.Etale.exists_fibreProd_of_left_eq a a' x x' (hx.trans hx'.symm)
    refine ⟨N, q ≫ a, n, ?_, (Scheme.Hom.comp_apply q.left a.left n).trans ((congrArg a.left hn).trans hx)⟩
    have e₁ : F.obj.map (q ≫ a).op y = κ.γ N (κ.val y w) := by rw [op_comp, Functor.map_comp_apply, hV, κ.map_γ]
    have e₂ : F.obj.map (q ≫ a).op y' = κ.γ N (κ.val y' w) := by rw [hq, op_comp, Functor.map_comp_apply, hV', κ.map_γ]
    rw [e₁, e₂, h]
  · rintro ⟨V, g, x, hg, rfl⟩
    rw [← κ.val_map g y x, ← κ.val_map g y' x, hg]

/-- The part where two sections of a constant sheaf agree is open and closed. -/
lemma isClosed_etaleAgreementLocus_of_constantValue {E : Type u} (κ : ConstantValue F E) {W : T.Etale} (y y' : F.obj.obj (op W)) :
    IsClosed (etaleAgreementLocus F y y') := by
  have h₁ : etaleAgreementLocus F y y' = {w | κ.val y w = κ.val y' w} := Set.ext fun w ↦ (val_eq_val_iff κ y y' w).symm
  rw [h₁, ← isOpen_compl_iff]
  exact ((κ.isLocallyConstant_val y).prodMk (κ.isLocallyConstant_val y')) {q | ¬ q.1 = q.2}

/-- The part where two sections agree, after a restriction to a scheme étale over the base. -/
lemma mem_etaleAgreementLocus_etaleRestrict {X₁ : Scheme.{u}} (e : X₁ ⟶ T) [Etale e] {W : T.Etale} {Z : X₁.Etale} (p : (Scheme.Etale.map e).obj Z ⟶ W)
    (y y' : F.obj.obj (op W)) {r r' : ((Scheme.etaleRestrict e).obj F).obj.obj (op Z)} (hr : F.obj.map p.op y = r) (hr' : F.obj.map p.op y' = r')
    (z : Z.left) : z ∈ etaleAgreementLocus ((Scheme.etaleRestrict e).obj F) r r' ↔ p.left z ∈ etaleAgreementLocus F y y' := by
  subst hr hr'
  constructor
  · rintro ⟨V, g, x, hg, rfl⟩
    refine ⟨(Scheme.Etale.map e).obj V, (Scheme.Etale.map e).map g ≫ p, x, ?_, Scheme.Hom.comp_apply g.left p.left x⟩
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact hg
  · rintro ⟨V, g, x, hg, hx⟩
    obtain ⟨N, q, q', n, hq, hn, hn'⟩ := Scheme.Etale.exists_fibreProd_of_left_eq g p x z hx
    have hq'e := etale_left q'
    have hZ : Etale Z.hom := Z.prop
    let N₁ : X₁.Etale := Scheme.Etale.mk (q'.left ≫ Z.hom)
    let b : N₁ ⟶ Z := MorphismProperty.Over.homMk q'.left rfl
    let j : (Scheme.Etale.map e).obj N₁ ⟶ N := MorphismProperty.Over.homMk (𝟙 _) (by
      refine (Category.id_comp _).trans ((MorphismProperty.Over.w q').symm.trans ?_)
      exact (Category.assoc _ _ _).symm)
    have hj : (Scheme.Etale.map e).map b ≫ p = j ≫ q ≫ g := by
      rw [hq]
      exact MorphismProperty.Over.Hom.ext (congrArg (· ≫ p.left) (Category.id_comp q'.left).symm |>.trans (Category.assoc _ _ _))
    refine ⟨N₁, b, n, ?_, hn'⟩
    change F.obj.map ((Scheme.Etale.map e).map b).op (F.obj.map p.op y) = F.obj.map ((Scheme.Etale.map e).map b).op (F.obj.map p.op y')
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, hj, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
      Functor.map_comp_apply, Functor.map_comp_apply, hg]

/-- The part where two sections of a locally constant sheaf agree is open and closed. -/
theorem isClopen_etaleAgreementLocus (hF : Scheme.IsLocallyConstantSheaf F) {W : T.Etale} (y y' : F.obj.obj (op W)) :
    IsClopen (etaleAgreementLocus F y y') := by
  refine ⟨isOpen_compl_iff.1 ?_, Scheme.isOpen_etaleAgreementLocus y y'⟩
  rw [isOpen_iff_forall_mem_open]
  intro w hw
  obtain ⟨X₁, e, he, x₁, hx₁, E, ⟨i⟩⟩ := hF (W.hom w)
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue (i.symm ≪≫ (Scheme.etalePullbackIsoRestrict e).app F)
  have hWe : Etale W.hom := W.prop
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := e) w x₁ hx₁.symm
  let Z : X₁.Etale := Scheme.Etale.mk (pullback.snd W.hom e)
  let p : (Scheme.Etale.map e).obj Z ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom e) pullback.condition
  have hp := etale_left p
  obtain ⟨r, hr⟩ : ∃ r : ((Scheme.etaleRestrict e).obj F).obj.obj (op Z), F.obj.map p.op y = r := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r' : ((Scheme.etaleRestrict e).obj F).obj.obj (op Z), F.obj.map p.op y' = r' := ⟨_, rfl⟩
  have hcl := isClosed_etaleAgreementLocus_of_constantValue κ r r'
  refine ⟨p.left '' (etaleAgreementLocus ((Scheme.etaleRestrict e).obj F) r r')ᶜ, ?_, p.left.isOpenMap _ hcl.isOpen_compl, ⟨z, fun h ↦ hw ?_, hz⟩⟩
  · rintro _ ⟨z', hz', rfl⟩ h
    exact hz' ((mem_etaleAgreementLocus_etaleRestrict e p y y' hr hr' z').2 h)
  · exact hz ▸ (mem_etaleAgreementLocus_etaleRestrict e p y y' hr hr' z).1 h

end Agree

section Fibres

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {U : S.Etale}

/-- If `f` is `0`-acyclic, an open and closed part of `X ×_S V` which contains the section is everything. -/
lemma eq_univ_of_isClopen_overObj (hf : IsZeroAcyclic f) (ho : o ≫ f = 𝟙 S) (V : U.left.Etale) {D : Set (RigidTorsor.overObj f V).left} (hD : IsClopen D)
    (σ : V.left ⟶ (RigidTorsor.overObj f V).left) (hσ₁ : σ ≫ RigidTorsor.overObjBase f V = 𝟙 _)
    (hσ₂ : σ ≫ (RigidTorsor.overObj f V).hom = V.hom ≫ secAt ho U) (hs : ∀ v, σ v ∈ D) : D = Set.univ := by
  have hVe : Etale V.hom := V.prop
  let V₁ : S.Etale := etaleOver U V.hom
  let φ : overEtale f V₁ ⟶ (RigidTorsor.overObj f V).left := pullback.lift (overBase f V₁) (overMap f (etaleOverHom U V.hom))
    (overMap_base f (etaleOverHom U V.hom)).symm
  have hφ₁ : φ ≫ RigidTorsor.overObjBase f V = overBase f V₁ := pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ (RigidTorsor.overObj f V).hom = overMap f (etaleOverHom U V.hom) := pullback.lift_snd _ _ _
  have hsec : secAt ho V₁ ≫ φ = σ := by
    refine pullback.hom_ext (f := V.hom) (g := overBase f U) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ₁).trans ((secAt_base ho V₁).trans hσ₁.symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ₂).trans ((secAt_overMap ho _).trans hσ₂.symm))
  have h₁ : φ ⁻¹' D = Set.univ := eq_univ_of_isClopen_of_secAt_mem (ho := ho) hf V₁ (hD.preimage φ.continuous) fun v ↦ by
    have h₂ : φ (secAt ho V₁ v) = σ v := (Scheme.Hom.comp_apply _ _ v).symm.trans congr($hsec v)
    exact (congrArg (· ∈ D) h₂).mpr (hs v)
  let ψ : (RigidTorsor.overObj f V).left ⟶ overEtale f V₁ := pullback.lift (RigidTorsor.overObjBase f V)
    ((RigidTorsor.overObj f V).hom ≫ overProj f U) (by
      change RigidTorsor.overObjBase f V ≫ V.hom ≫ U.hom = _
      have h₂ : RigidTorsor.overObjBase f V ≫ V.hom = (RigidTorsor.overObj f V).hom ≫ overBase f U := pullback.condition
      rw [reassoc_of% h₂, Category.assoc]
      exact congrArg (_ ≫ ·) pullback.condition)
  have hψ : ψ ≫ φ = 𝟙 _ := by
    refine pullback.hom_ext (f := V.hom) (g := overBase f U) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ₁).trans ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ₂).trans (Eq.trans ?_ (Category.id_comp _).symm))
      apply pullback.hom_ext
      · change (ψ ≫ overMap f (etaleOverHom U V.hom)) ≫ overBase f U = (RigidTorsor.overObj f V).hom ≫ overBase f U
        rw [Category.assoc, overMap_base, ← Category.assoc]
        exact (congrArg (· ≫ V.hom) (pullback.lift_fst _ _ _)).trans pullback.condition
      · change (ψ ≫ overMap f (etaleOverHom U V.hom)) ≫ overProj f U = (RigidTorsor.overObj f V).hom ≫ overProj f U
        rw [Category.assoc, overMap_proj]
        exact pullback.lift_snd _ _ _
  refine Set.eq_univ_of_forall fun d ↦ ?_
  have h₂ : ψ d ∈ φ ⁻¹' D := h₁ ▸ Set.mem_univ _
  have h₃ : φ (ψ d) = d := (Scheme.Hom.comp_apply _ _ d).symm.trans congr($hψ d)
  exact (congrArg (· ∈ D) h₃).mp h₂

/-- Let `f` be `0`-acyclic, with a section, and `F` a locally constant sheaf with finite values on `X ×_S U`. The direct image of `F` on `U` has finite
fibres: the fibre at a point is contained in the fibre of `F` at the point of the section. -/
theorem finite_fibres_pushforward_of_section (hf : IsZeroAcyclic f) (ho : o ≫ f = 𝟙 S) {F : Sheaf (overEtale f U).smallEtaleTopology (Type u)}
    (hF : Scheme.IsLocallyConstantFiniteSheaf F) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ U.left) :
    Finite (((etalePullback ξ).obj ((etalePushforward (overBase f U)).obj F)).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) := by
  let A := (etalePushforward (overBase f U)).obj F
  let top := Scheme.Etale.top (Spec (.of Ω))
  let p : Spec (.of Ω) ⟶ overEtale f U := ξ ≫ secAt ho U
  have hfin : Finite (((etalePullback p).obj F).obj.obj (op top)) := finite_sections_of_isLocallyConstantFiniteSheaf (hF.etalePullback p)
  choose W k hk y hy using exists_etale_app_eq_of_isSepClosed ξ A
  -- the section over `W`, and its point
  let sec (N : U.left.Etale) : N.left ⟶ (RigidTorsor.overObj f N).left := pullback.lift (𝟙 _) (N.hom ≫ secAt ho U) (by
    rw [Category.assoc, secAt_base, Category.id_comp]
    exact (Category.comp_id _).symm)
  have hsec₁ (N : U.left.Etale) : sec N ≫ RigidTorsor.overObjBase f N = 𝟙 _ := pullback.lift_fst _ _ _
  have hsec₂ (N : U.left.Etale) : sec N ≫ (RigidTorsor.overObj f N).hom = N.hom ≫ secAt ho U := pullback.lift_snd _ _ _
  have hsecm {N N' : U.left.Etale} (b : N' ⟶ N) : sec N' ≫ ((Scheme.Etale.pullback (overBase f U)).map b).left = b.left ≫ sec N := by
    refine pullback.hom_ext (f := N.hom) (g := overBase f U) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_fst _ b)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) (hsec₁ N')).trans ((Category.id_comp _).trans ?_))
      exact ((Category.assoc _ _ _).trans ((congrArg (b.left ≫ ·) (hsec₁ N)).trans (Category.comp_id _))).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_snd _ b)).trans ((hsec₂ N').trans ?_))
      rw [← MorphismProperty.Over.w b, Category.assoc]
      exact ((Category.assoc _ _ _).trans (congrArg (b.left ≫ ·) (hsec₂ N))).symm
  have hpt {N : U.left.Etale} (l : Spec (.of Ω) ⟶ N.left) (hl : l ≫ N.hom = top.hom ≫ ξ) : (l ≫ sec N) ≫ (RigidTorsor.overObj f N).hom = top.hom ≫ p := by
    rw [Category.assoc, hsec₂, reassoc_of% hl]
  let β (z : ((etalePullback ξ).obj A).obj.obj (op top)) : ((etalePullback p).obj F).obj.obj (op top) :=
    (sheafUnitMap p F).app (W := RigidTorsor.overObj f (W z)) (V := top) (k z ≫ sec (W z)) (hpt (k z) (hk z)) (y z)
  refine Finite.of_injective β fun z z' hzz ↦ ?_
  -- a common étale scheme
  let N := Scheme.Etale.fibreProd (W z) (W z')
  let q : N ⟶ W z := Scheme.Etale.fibreFst _ _
  let q' : N ⟶ W z' := Scheme.Etale.fibreSnd _ _
  let l : Spec (.of Ω) ⟶ N.left := pullback.lift (k z) (k z') ((hk z).trans (hk z').symm)
  have hl₁ : l ≫ q.left = k z := pullback.lift_fst _ _ _
  have hl₂ : l ≫ q'.left = k z' := pullback.lift_snd _ _ _
  have hl : l ≫ N.hom = top.hom ≫ ξ := by rw [← MorphismProperty.Over.w q, reassoc_of% hl₁, hk]
  let x : F.obj.obj (op (RigidTorsor.overObj f N)) := A.obj.map q.op (y z)
  let x' : F.obj.obj (op (RigidTorsor.overObj f N)) := A.obj.map q'.op (y z')
  -- the sections agree at the point
  have hc {W₀ : U.left.Etale} (b : N ⟶ W₀) : (l ≫ sec N) ≫ ((Scheme.Etale.pullback (overBase f U)).map b).left = (l ≫ b.left) ≫ sec W₀ := by
    rw [Category.assoc, hsecm, Category.assoc]
  have e₁ : (sheafUnitMap p F).app (W := RigidTorsor.overObj f N) (V := top) (l ≫ sec N) (hpt l hl) x = β z :=
    (sheafUnitMap p F).app_map (W := RigidTorsor.overObj f (W z)) (W' := RigidTorsor.overObj f N) (V := top) (l ≫ sec N) (hpt l hl)
      ((Scheme.Etale.pullback (overBase f U)).map q) (k z ≫ sec (W z)) (hpt (k z) (hk z)) ((hc q).trans (by rw [hl₁])) (y z)
  have e₂ : (sheafUnitMap p F).app (W := RigidTorsor.overObj f N) (V := top) (l ≫ sec N) (hpt l hl) x' = β z' :=
    (sheafUnitMap p F).app_map (W := RigidTorsor.overObj f (W z')) (W' := RigidTorsor.overObj f N) (V := top) (l ≫ sec N) (hpt l hl)
      ((Scheme.Etale.pullback (overBase f U)).map q') (k z' ≫ sec (W z')) (hpt (k z') (hk z')) ((hc q').trans (by rw [hl₂])) (y z')
  obtain ⟨M, b, m, hm, hb⟩ := (isInverseImage_sheafUnitMap p F).eq_local _ x x' top (l ≫ sec N) (hpt l hl) (e₁.trans (hzz.trans e₂.symm)) (closedPoint Ω)
  -- they agree near the point of the section, so everywhere over a neighbourhood
  have hclop := isClopen_etaleAgreementLocus hF.isLocallyConstantSheaf x x'
  let O : N.left.Opens := ⟨sec N ⁻¹' etaleAgreementLocus F x x', hclop.2.preimage (sec N).continuous⟩
  have hO : l (closedPoint Ω) ∈ O := ⟨M, b, m, hb, hm.trans (Scheme.Hom.comp_apply _ _ _)⟩
  obtain ⟨n₁, hn₁⟩ := mem_range_openEtaleι N O hO
  let N₁ := openEtale N O
  let ι : N₁ ⟶ N := openEtaleι N O
  let ι' : RigidTorsor.overObj f N₁ ⟶ RigidTorsor.overObj f N := (Scheme.Etale.pullback (overBase f U)).map ι
  have hall : etaleAgreementLocus F (F.obj.map ι'.op x) (F.obj.map ι'.op x') = Set.univ := by
    refine eq_univ_of_isClopen_overObj hf ho N₁ (isClopen_etaleAgreementLocus hF.isLocallyConstantSheaf _ _) (sec N₁) (hsec₁ N₁) (hsec₂ N₁) fun v ↦ ?_
    obtain ⟨M', b', m', hb', hm'⟩ : sec N (ι.left v) ∈ etaleAgreementLocus F x x' := openEtaleι_mem N O v
    have h₁ : ι'.left (sec N₁ v) = sec N (ι.left v) :=
      (Scheme.Hom.comp_apply _ _ v).symm.trans (congr($(hsecm ι) v).trans (Scheme.Hom.comp_apply _ _ v))
    obtain ⟨Z, r, r', z₀, hr, -, hz₀⟩ := Scheme.Etale.exists_fibreProd_of_left_eq b' ι' m' (sec N₁ v) (hm'.trans h₁.symm)
    refine ⟨Z, r', z₀, ?_, hz₀⟩
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← hr, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hb']
  have hxx : A.obj.map ι.op (A.obj.map q.op (y z)) = A.obj.map ι.op (A.obj.map q'.op (y z')) := Scheme.eq_of_etaleAgreementLocus_eq_univ (F := F) (by
    intro v
    exact hall ▸ Set.mem_univ v)
  -- so the two elements of the fibre are equal
  have hιe := etale_left ι
  obtain ⟨l₁, hl₁', -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed ι.left l n₁ (hn₁.trans (congrArg l (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))
  have hl₁h : l₁ ≫ N₁.hom = top.hom ≫ ξ := by rw [← MorphismProperty.Over.w ι, reassoc_of% hl₁', hl]
  have e₃ := (sheafUnitMap ξ A).app_map (V := top) l₁ hl₁h (ι ≫ q) (k z) (hk z)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q.left) hl₁').trans hl₁)) (y z)
  have e₄ := (sheafUnitMap ξ A).app_map (V := top) l₁ hl₁h (ι ≫ q') (k z') (hk z')
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q'.left) hl₁').trans hl₂)) (y z')
  rw [← hy z, ← hy z', ← e₃, ← e₄, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hxx]

end Fibres

section Main

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {L : Set ℕ}

/-- A locally constant sheaf with finite values is constructible, locally for the étale topology. -/
lemma isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf {A : Sheaf S.smallEtaleTopology (Type u)}
    (hA : Scheme.IsLocallyConstantFiniteSheaf A) : IsEtaleLocallyConstructible A := fun s ↦
  ⟨S, 𝟙 S, inferInstance, ⟨s, rfl⟩, (hA.etalePullback (𝟙 S)).isConstructibleSheaf⟩

/-- **XIII 1.16 for a morphism with a section**: let `S` be locally noetherian, `f : X ⟶ S` a `0`-acyclic and locally `0`-acyclic morphism with a section,
`U` étale over `S`, and `F` a locally constant sheaf with finite values on `X ×_S U`, which is cohomologically proper in dimension `≤ 0`. Then the direct
image of `F` on `U` is locally constant with finite values. SGA asks that the direct image is constructible; here this follows from the section. -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_section [IsLocallyNoetherian S] (hf₀ : IsZeroAcyclic f) (hf : f.IsLocallyZeroAcyclic)
    (ho : o ≫ f = 𝟙 S) {U : S.Etale} {F : Sheaf (overEtale f U).smallEtaleTopology (Type u)} (hF : Scheme.IsLocallyConstantFiniteSheaf F)
    (hcp : IsCohomologicallyProperLEZero (𝟙 U.left) (overBase f U) F) :
    Scheme.IsLocallyConstantFiniteSheaf ((etalePushforward (overBase f U)).obj F) := by
  have hU : Etale U.hom := U.prop
  have hUn : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian (show U.left ⟶ S from U.hom)
  have hfU := isLocallyAcyclicFor_of_isPullback hf (isPullback_over f U) (Scheme.Hom.isLocallyIntegral_of_weaklyEtale U.hom)
  exact isLocallyConstantFiniteSheaf_of_finite_fibres
    (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hfU)
    fun _ _ _ ξ ↦ finite_fibres_pushforward_of_section hf₀ ho hF ξ

/-- **XIII 4.1, for a locally noetherian base and a morphism with a section** (the form used in XIII 4.7): let `S` be connected and locally noetherian, and
`f : X ⟶ S` a `0`-acyclic and locally `0`-acyclic morphism, with a section. Let `L` be a set of primes. Suppose that, for every étale covering `S'` of `S`
such that `X' = X ×_S S'` is connected, and every étale covering `E` of `X'` which is a quotient of a Galois covering whose group is an `L`-group, `E` is
cohomologically proper relative to `S'` in dimension `≤ 0`. Then for every geometric point `s` of `S`, with `X_s` connected, and every geometric point `a` of
`X_s`, the sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. (In XIII 4.1 it is also asked that `f'_* E` is constructible. SGA 4.7 asks that
`S` is arcwise connected, which is weaker than connected and locally noetherian.) -/
theorem isProLExact_of_section_of_isLocallyNoetherian [ConnectedSpace S] [IsLocallyNoetherian S] (hf₀ : IsZeroAcyclic f) (hf : f.IsLocallyZeroAcyclic)
    (ho : o ≫ f = 𝟙 S)
    (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), ConnectedSpace ↥(pullback S'.hom f) → IsLGaloisQuotient L E →
      IsCohomologicallyProperLEZero (𝟙 S'.left) (pullback.fst S'.hom f) ((etaleYoneda _).obj (fEtObj E)))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  refine isProLExact_of_isLocallyZeroAcyclic hf hf₀ L (fun S' E hc hEL ↦ ⟨hE S' E hc hEL, ?_⟩) s a
  have hEf : IsFinite (fEtObj E).hom := E.prop.1
  exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_pushforward_of_section (U := fEtObj S') hf₀ hf ho
    (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)) (hE S' E hc hEL))

/-- The sheaf of automorphisms of a torsor under a finite constant group is locally constant. -/
lemma isLocallyConstantFiniteSheaf_homSheaf_locConstGroup {C : Type u} [Group C] [Finite C] {U : S.Etale} (P : R1Torsor f (locConstGroup X C) U) :
    Scheme.IsLocallyConstantFiniteSheaf (Torsor.homSheaf P P) := by
  have hF := isSheaf_locConstGroup X C
  have hlc : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF) := (locConstConstantGroup X C).isLocallyConstantFiniteSheaf hF
  have hF₁ := isSheaf_restrictGroup hF (overProj f U)
  have hlc₁ : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF₁) :=
    (hlc.etalePullback (overProj f U)).of_iso ((Scheme.etalePullbackIsoRestrict (overProj f U)).app (groupSheaf hF))
  exact isLocallyConstantFiniteSheaf_homSheaf P P (Scheme.isLocallyConstantFiniteSheaf_torsor hF₁ hlc₁ P)

/-- **XIII 4.3 for a locally noetherian base** (the form used in XIII 4.7): let `S` be connected and locally noetherian, `L` a set of primes, `f : X ⟶ S` a
morphism which is `0`-acyclic and locally `1`-aspherical for `L`, and `o` a section of `f`. Suppose that the constant sheaves of `L`-groups on `X` are
cohomologically proper relative to `S` in dimension `≤ 1`, and that the fibres of `R¹f_* C` are finite for each `L`-group `C`. Then for every geometric point
`s` of `S`, with `X_s` connected, and every geometric point `a` of `X_s`, the sequence `1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. (In
XIII 4.3 it is asked that the direct image of the stack of torsors is `1`-constructible and that `f'_* E` is constructible.) -/
theorem isProLShortExact_of_section_of_isLocallyNoetherian [ConnectedSpace S] [IsLocallyNoetherian S] (hf₀ : IsZeroAcyclic f)
    (hf : IsLocallyOneAspherical L f) (ho : o ≫ f = 𝟙 S)
    (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hR : ∀ (C : Type u) [Group C], IsLGroup L C → ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ S),
      Finite (((etalePullback ξ).obj (directImageR1 f (isSheaf_locConstGroup X C))).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLShortExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  have hf' := hf.isLocallyZeroAcyclic
  refine isProLShortExact_of_section hf₀ hf ho hF (fun C _ hC ↦ ?_) (fun C _ hC U P ↦ ?_) (fun S' E hc hEL ↦ ?_) s a
  · exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_of_finite_fibres
      (isConstantAlongSpecializations_directImageR1 (isLocallyConstantIndLGroup_locConstGroup hC) (hF C hC) hf) (hR C hC))
  · have hfin : Finite C := hC.1
    have hcpe : IsCohomologicallyProperLEZero U.hom (overBase f U) (Torsor.homSheaf P P) := by
      have hU : Etale U.hom := U.prop
      have h₁ := (isCohomologicallyProperLEZeroGroup_iff_homSheaf (isSheaf_locConstGroup X C)).1 (hF C hC).1 U.hom (overProj f U) (overBase f U)
        (isPullback_over f U) P P
      rwa [Category.comp_id] at h₁
    have hU : Etale U.hom := U.prop
    have hcpH : IsCohomologicallyProperLEZero (𝟙 U.left) (overBase f U) (Torsor.homSheaf P P) := hcpe.of_etale_base
    exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_pushforward_of_section hf₀ hf' ho
      (isLocallyConstantFiniteSheaf_homSheaf_locConstGroup P) hcpH)
  · have hS' : Etale S'.hom := S'.prop.2
    have hEf : IsFinite (fEtObj E).hom := E.prop.1
    exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_pushforward_of_section (U := fEtObj S') hf₀ hf' ho
      (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E))
      (isCohomologicallyProperLEZero_of_isLGaloisQuotient hF (IsPullback.of_hasPullback S'.hom f).flip hEL))

end Main

end SGA.SGA1.ExposeXIII
