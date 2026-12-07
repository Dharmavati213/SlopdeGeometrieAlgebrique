/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ProperBaseChange
import SGA.SGA1.ExposeXIII.BigStackHomSheaf

/-!
# SGA 1, Exposé XIII, 1.4 and 1.8 for stacks, in dimension `≤ 0`

Let `f : X ⟶ Y` be proper, and `𝓕` a prestack on the `X`-schemes which comes from the étale site of `X`.

* `IsFullUnder.of_vertical`, `IsFaithfulUnder.of_vertical`: it is enough to treat arrows over isomorphisms of the bases.
* `isCohomologicallyProperStackLEZero_of_isProper`: XIII 1.4, dimension `≤ 0`.
* `IsCohomologicallyProperStackLEZero.comp_of_isProper`: XIII 1.8, dimension `≤ 0`.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y Z S : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X}

section Vertical

variable (hp : p.IsFiberedInGroupoids) {s : X ⟶ S}

include hp

/-- For `IsFullUnder`, it is enough to treat two objects with the same base. -/
lemma IsFullUnder.of_vertical (H : ∀ ⦃x y : 𝓕⦄ (m : p.obj x ≅ p.obj y), Etale (p.obj x).hom → Etale (p.obj y).hom →
    ∀ ⦃t : 𝓕⦄ (τ : t ⟶ x) (σ : t ⟶ y), EtaleOverBaseChange s (p.obj t) → p.map τ ≫ m.hom = p.map σ →
      EtaleLocally p t fun t' ρ ↦ ∃ (z : 𝓕) (i : z ⟶ x) (j : z ⟶ y) (ω : t' ⟶ z),
        Etale (p.obj z).hom ∧ ω ≫ i = ρ ≫ τ ∧ ω ≫ j = ρ ≫ σ) : IsFullUnder s p := by
  intro x y hx hy t τ σ ht
  -- the product of the bases
  let W : Over X := Over.mk (pullback.fst (p.obj x).hom (p.obj y).hom ≫ (p.obj x).hom)
  let a : W ⟶ p.obj x := Over.homMk (pullback.fst (p.obj x).hom (p.obj y).hom) rfl
  let b : W ⟶ p.obj y := Over.homMk (pullback.snd (p.obj x).hom (p.obj y).hom) pullback.condition.symm
  have hW : Etale W.hom := by
    change Etale (pullback.fst (p.obj x).hom (p.obj y).hom ≫ (p.obj x).hom)
    infer_instance
  obtain ⟨x₁, e, α, hα⟩ := exists_lift hp a
  obtain ⟨y₁, e', β, hβ⟩ := exists_lift hp b
  let c : p.obj t ⟶ W := Over.homMk (pullback.lift (p.map τ).left (p.map σ).left (by rw [Over.w, Over.w])) (by
    change pullback.lift _ _ _ ≫ pullback.fst (p.obj x).hom (p.obj y).hom ≫ (p.obj x).hom = _
    rw [pullback.lift_fst_assoc, Over.w])
  have hca : c ≫ a = p.map τ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hcb : c ≫ b = p.map σ := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  obtain ⟨τ₁, ⟨hτ, hτ'⟩, -⟩ := hp.unique_lift α τ (c ≫ e.inv) (by rw [hα, Category.assoc, e.inv_hom_id_assoc, hca])
  obtain ⟨σ₁, ⟨hσ, hσ'⟩, -⟩ := hp.unique_lift β σ (c ≫ e'.inv) (by rw [hβ, Category.assoc, e'.inv_hom_id_assoc, hcb])
  refine (H (e ≪≫ e'.symm) (etale_hom_of_iso e hW) (etale_hom_of_iso e' hW) τ₁ σ₁ ht (by
    rw [hτ, hσ, Iso.trans_hom, Iso.symm_hom, Category.assoc, e.inv_hom_id_assoc])).mono ?_
  rintro t' ρ ⟨z, i, j, ω, hz, h₁, h₂⟩
  exact ⟨z, i ≫ α, j ≫ β, ω, hz, by rw [reassoc_of% h₁, hτ'], by rw [reassoc_of% h₂, hσ']⟩

/-- For `IsFaithfulUnder`, it is enough to treat arrows over isomorphisms of the bases. -/
lemma IsFaithfulUnder.of_vertical (H : ∀ ⦃x y : 𝓕⦄ (m : p.obj x ≅ p.obj y) (φ ψ : x ⟶ y), Etale (p.obj x).hom → Etale (p.obj y).hom →
    p.map φ = m.hom → p.map ψ = m.hom → ∀ ⦃t : 𝓕⦄ (τ : t ⟶ x), EtaleOverBaseChange s (p.obj t) → τ ≫ φ = τ ≫ ψ →
      EtaleLocally p t fun t' ρ ↦ ∃ (z : 𝓕) (i : z ⟶ x) (ω : t' ⟶ z), Etale (p.obj z).hom ∧ i ≫ φ = i ≫ ψ ∧ ω ≫ i = ρ ≫ τ) : IsFaithfulUnder s p := by
  intro x y φ ψ hx hy hφψ t τ ht hτ
  obtain ⟨y₁, e, β, hβ⟩ := exists_lift hp (p.map φ)
  obtain ⟨φ₁, ⟨hφ, hφ'⟩, -⟩ := hp.unique_lift β φ e.inv (by rw [hβ, e.inv_hom_id_assoc])
  obtain ⟨ψ₁, ⟨hψ, hψ'⟩, -⟩ := hp.unique_lift β ψ e.inv (by rw [hβ, e.inv_hom_id_assoc, hφψ])
  have h₁ : τ ≫ φ₁ = τ ≫ ψ₁ := hom_ext_of_groupoid hp β (by rw [p.map_comp, p.map_comp, hφ, hψ]) (by
    rw [Category.assoc, Category.assoc, hφ', hψ', hτ])
  refine (H e.symm φ₁ ψ₁ hx (etale_hom_of_iso e hx) hφ hψ τ ht h₁).mono ?_
  rintro t' ρ ⟨z, i, ω, hz, h₂, h₃⟩
  exact ⟨z, i, ω, hz, by rw [← hφ', ← hψ', reassoc_of% h₂], h₃⟩

end Vertical

section Restriction

variable (hp : p.IsFiberedInGroupoids) {f : X ⟶ Y}

omit hp in
/-- A scheme isomorphic to a fibre product gives a cartesian square. -/
lemma isPullback_of_iso_pullback {T V W P : Scheme.{u}} (q : T ⟶ V) (w : W ⟶ V) (i : P ⟶ pullback w q) [IsIso i] :
    IsPullback (i ≫ pullback.snd w q) (i ≫ pullback.fst w q) q w :=
  IsPullback.of_iso (IsPullback.of_hasPullback w q).flip (asIso i).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

lemma resLeft_snd_comp (A : Pushforward f p) (W : A.base.left.Etale) :
    (resLeft hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ≫ pullback.snd W.hom A.proj) ≫ (p.obj A.obj).hom =
      (p.obj (res hp A.obj ((Scheme.Etale.pullback A.proj).obj W))).hom := by
  rw [← Over.w (p.map (resHom hp A.obj ((Scheme.Etale.pullback A.proj).obj W))), map_resHom_left]
  rfl

lemma isPullback_restrict (A : Pushforward f p) (W : A.base.left.Etale) :
    IsPullback (p.obj (res hp A.obj ((Scheme.Etale.pullback A.proj).obj W))).hom
      (resLeft hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ≫ pullback.fst W.hom A.proj) f (W.hom ≫ A.base.hom) := by
  have h₂ := (isPullback_of_iso_pullback A.proj W.hom (resLeft hp A.obj ((Scheme.Etale.pullback A.proj).obj W))).paste_horiz A.isPullback
  rw [resLeft_snd_comp] at h₂
  exact h₂

/-- The restriction of an object of the direct image to an étale scheme. -/
def Pushforward.restrict (A : Pushforward f p) (W : A.base.left.Etale) : Pushforward f p where
  base := Over.mk (W.hom ≫ A.base.hom)
  obj := res hp A.obj ((Scheme.Etale.pullback A.proj).obj W)
  proj := resLeft hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ≫ pullback.fst W.hom A.proj
  isPullback := isPullback_restrict hp A W

lemma restrictHom_comm (A : Pushforward f p) (W : A.base.left.Etale) :
    (p.map (resHom hp A.obj ((Scheme.Etale.pullback A.proj).obj W))).left ≫ A.proj =
      (resLeft hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ≫ pullback.fst W.hom A.proj) ≫ W.hom := by
  rw [map_resHom_left]
  exact (Category.assoc _ _ _).trans ((congrArg (resLeft hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ≫ ·) pullback.condition.symm).trans
    (Category.assoc _ _ _).symm)

/-- The arrow from the restriction. -/
def Pushforward.restrictHom (A : Pushforward f p) (W : A.base.left.Etale) : A.restrict hp W ⟶ A :=
  Pushforward.Hom.mk (A := A.restrict hp W) (B := A) (Over.homMk (U := Over.mk (W.hom ≫ A.base.hom)) W.hom rfl) (resHom hp A.obj ((Scheme.Etale.pullback A.proj).obj W))
    (restrictHom_comm hp A W)

variable {A D : Pushforward f p} (τ : D ⟶ A)

lemma restrictOver_comm {W : A.base.left.Etale} {N : D.base.left.Etale} (k : N.left ⟶ W.left)
    (hk : k ≫ W.hom = N.hom ≫ (Pushforward.baseHom τ).left) :
    (p.map (resOver hp (Pushforward.objHom τ) (SectionMap.directImageMap (Pushforward.comm τ) k hk)
        (SectionMap.directImageMap_hom (Pushforward.comm τ) k hk))).left ≫
        resLeft hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ≫ pullback.fst W.hom A.proj =
      (resLeft hp D.obj ((Scheme.Etale.pullback D.proj).obj N) ≫ pullback.fst N.hom D.proj) ≫ k := by
  have h₁ := resOver_left hp (Pushforward.objHom τ) (SectionMap.directImageMap (Pushforward.comm τ) k hk)
    (SectionMap.directImageMap_hom (Pushforward.comm τ) k hk)
  have h₂ := SectionMap.directImageMap_fst (Pushforward.comm τ) k hk
  rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
  exact congrArg (resLeft hp D.obj ((Scheme.Etale.pullback D.proj).obj N) ≫ ·) h₂

/-- The arrow between the restrictions. -/
def Pushforward.restrictOver {W : A.base.left.Etale} {N : D.base.left.Etale} (k : N.left ⟶ W.left)
    (hk : k ≫ W.hom = N.hom ≫ (Pushforward.baseHom τ).left) : D.restrict hp N ⟶ A.restrict hp W :=
  Pushforward.Hom.mk (A := D.restrict hp N) (B := A.restrict hp W)
    (Over.homMk (U := Over.mk (N.hom ≫ D.base.hom)) (V := Over.mk (W.hom ≫ A.base.hom)) k ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ A.base.hom) hk).trans ((Category.assoc _ _ _).trans (congrArg (N.hom ≫ ·) (Over.w (Pushforward.baseHom τ)))))))
    (resOver hp (Pushforward.objHom τ) (SectionMap.directImageMap (Pushforward.comm τ) k hk) (SectionMap.directImageMap_hom (Pushforward.comm τ) k hk))
    (restrictOver_comm hp τ k hk)

lemma Pushforward.restrictOver_hom {W : A.base.left.Etale} {N : D.base.left.Etale} (k : N.left ⟶ W.left)
    (hk : k ≫ W.hom = N.hom ≫ (Pushforward.baseHom τ).left) :
    Pushforward.restrictOver hp τ k hk ≫ A.restrictHom hp W = D.restrictHom hp N ≫ τ :=
  Pushforward.hom_ext (Over.OverMorphism.ext hk) (resOver_hom hp (Pushforward.objHom τ) _
    (SectionMap.directImageMap_hom (Pushforward.comm τ) k hk))

/-- A property which holds on restrictions to étale neighbourhoods holds locally. -/
lemma Pushforward.etaleLocally_of_restrict {P : ∀ D' : Pushforward f p, (D' ⟶ D) → Prop}
    (h : ∀ y : D.base.left, ∃ (N : D.base.left.Etale) (n : N.left), N.hom n = y ∧ P (D.restrict hp N) (D.restrictHom hp N)) :
    EtaleLocally (Pushforward.proj' f p) D P := fun y ↦ by
  obtain ⟨N, n, hn, hP⟩ := h y
  exact ⟨D.restrict hp N, D.restrictHom hp N, N.prop, ⟨n, hn⟩, hP⟩

end Restriction

section Proper

variable (hp : p.IsFiberedInGroupoids) (H : IsEtalePrestack p) {f : X ⟶ Y} {s : Y ⟶ S}

/-- The object of `𝓕` of an object of the direct image over a base change is over a base change. -/
lemma etaleOverBaseChange_obj {D : Pushforward f p} (hD : EtaleOverBaseChange s D.base) : EtaleOverBaseChange (f ≫ s) (p.obj D.obj) := by
  obtain ⟨S', Y', t, g, s', e, hsq, he, hY⟩ := hD
  have h₁ := (IsPullback.of_hasPullback f g)
  let d : (p.obj D.obj).left ⟶ pullback f g := pullback.lift (p.obj D.obj).hom (D.proj ≫ e) (by rw [Category.assoc, hY, D.isPullback.w])
  have hd₁ : d ≫ pullback.fst f g = (p.obj D.obj).hom := pullback.lift_fst _ _ _
  have hd₂ : d ≫ pullback.snd f g = D.proj ≫ e := pullback.lift_snd _ _ _
  have h₂ : IsPullback d D.proj (pullback.snd f g) e := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f g) (h₂₂ := g) (v₁₃ := f) ?_ hd₂ h₁
    rw [hd₁, hY]
    exact D.isPullback
  exact ⟨S', pullback f g, t, pullback.fst f g, pullback.snd f g ≫ s', d, h₁.paste_vert hsq, MorphismProperty.of_isPullback h₂.flip he, hd₁⟩

/-- The base of an object of the direct image is étale. -/
lemma etale_obj_hom {A : Pushforward f p} (hA : Etale A.base.hom) : Etale (p.obj A.obj).hom :=
  MorphismProperty.of_isPullback A.isPullback.flip hA

/-- The isomorphism of the bases of two objects of `𝓕`, for an isomorphism of the bases of two objects of the direct image. -/
def objBaseIso {A B : Pushforward f p} (m : A.base ≅ B.base) : p.obj A.obj ≅ p.obj B.obj :=
  have hm : IsIso m.hom.left := isIso_left m
  have h₁ : IsPullback (p.obj A.obj).hom (A.proj ≫ m.hom.left) f B.base.hom := by
    refine IsPullback.of_iso A.isPullback (Iso.refl _) (Iso.refl _) (asIso m.hom.left) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  Over.isoMk (h₁.isoIsPullback _ _ B.isPullback) (h₁.isoIsPullback_hom_fst _ _ B.isPullback)

lemma objBaseIso_proj {A B : Pushforward f p} (m : A.base ≅ B.base) : (objBaseIso m).hom.left ≫ B.proj = A.proj ≫ m.hom.left :=
  have _ : IsIso m.hom.left := isIso_left m
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- The map of bases of an arrow is given by the map of `Y`-schemes. -/
lemma map_objHom_eq {A B D : Pushforward f p} (m : A.base ≅ B.base) (τ : D ⟶ A) (σ : D ⟶ B)
    (h : Pushforward.baseHom τ ≫ m.hom = Pushforward.baseHom σ) :
    p.map (Pushforward.objHom τ) ≫ (objBaseIso m).hom = p.map (Pushforward.objHom σ) := by
  refine Over.OverMorphism.ext (B.isPullback.hom_ext ?_ ?_)
  · rw [Over.w, Over.w]
  · rw [Over.comp_left, Category.assoc, objBaseIso_proj, ← Category.assoc, Pushforward.comm τ, Category.assoc, Pushforward.comm σ, ← h, Over.comp_left]

/-- An arrow from a restriction, over an isomorphism of the bases. -/
def Pushforward.homOfRes {A B : Pushforward f p} (m : A.base ≅ B.base) (W : A.base.left.Etale)
    (φ : res hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ⟶ B.obj)
    (hφ : p.map φ = p.map (resHom hp A.obj ((Scheme.Etale.pullback A.proj).obj W)) ≫ (objBaseIso m).hom) : A.restrict hp W ⟶ B :=
  Pushforward.Hom.mk (A := A.restrict hp W) (B := B) (Over.homMk (U := Over.mk (W.hom ≫ A.base.hom)) (W.hom ≫ m.hom.left)
    ((Category.assoc _ _ _).trans (congrArg (W.hom ≫ ·) (Over.w m.hom)))) φ (by
      have h₁ := restrictHom_comm hp A W
      rw [hφ, Over.comp_left, Category.assoc, objBaseIso_proj, ← Category.assoc, h₁]
      exact Category.assoc _ _ _)

variable [IsProper f]

include hp H in
/-- **XIII 1.4**, dimension `≤ 0`, the arrows: if `f` is proper, the direct image functor is full after every change of base. -/
theorem isFullUnder_of_isProper (Hf : IsFaithfulUnder (f ≫ s) p) (Hg : IsFullUnder (f ≫ s) p) : IsFullUnder s (Pushforward.proj' f p) := by
  refine IsFullUnder.of_vertical (Pushforward.isFiberedInGroupoids hp) ?_
  intro A B m hA hB D τ σ hD hm
  change A.base ≅ B.base at m
  change Pushforward.baseHom τ ≫ m.hom = Pushforward.baseHom σ at hm
  have hAp : IsProper A.proj := MorphismProperty.of_isPullback (P := @IsProper) A.isPullback ‹_›
  let n := objBaseIso (f := f) (p := p) (A := A) (B := B) m
  have hn : p.map (Pushforward.objHom τ) ≫ n.hom = p.map (Pushforward.objHom σ) := map_objHom_eq m τ σ hm
  have hsq := Pushforward.isPullback_hom τ
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app (homSheaf hp n.hom H)) := Scheme.isIso_etaleBaseChangeMap_of_isProper hsq _
  have hΘ : (homSectionMap hp n.hom (Pushforward.objHom τ)).IsInverseImage :=
    isInverseImage_homSectionMap hp (Pushforward.objHom τ) (f ≫ s) Hf Hg n (etale_obj_hom hA) (etale_obj_hom hB) (etaleOverBaseChange_obj hD)
  have hpush := SectionMap.IsInverseImage.pushSquare (A := homSheaf hp n.hom H) (A' := homSheaf hp (p.map (Pushforward.objHom τ) ≫ n.hom) H) hΘ hsq.w
  -- the section given by `σ`
  let T := Scheme.Etale.top D.base.left
  let ψ : (homPresheafOver hp (p.map (Pushforward.objHom τ) ≫ n.hom)).obj (op ((Scheme.Etale.pullback D.proj).obj T)) :=
    ⟨resHom hp D.obj _ ≫ Pushforward.objHom σ, by rw [p.map_comp, hn]⟩
  refine Pushforward.etaleLocally_of_restrict hp fun y ↦ ?_
  obtain ⟨N, a, W, k, hk, φ, ⟨v, hv⟩, hφ⟩ := hpush.exists_local T ψ y
  have haN : a.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
  let Z := A.restrict hp W
  let j : Z ⟶ B := Pushforward.homOfRes hp m W φ.1 φ.2
  refine ⟨N, v, ?_, Z, A.restrictHom hp W, j, Pushforward.restrictOver hp τ k hk, ?_, Pushforward.restrictOver_hom hp τ k hk, ?_⟩
  · rw [← haN]
    exact hv
  · have hW : Etale W.hom := W.prop
    change Etale (W.hom ≫ A.base.hom)
    have : Etale A.base.hom := hA
    infer_instance
  · have h₁ := congrArg Subtype.val hφ
    refine Pushforward.hom_ext ?_ ?_
    · refine Over.OverMorphism.ext ?_
      change k ≫ W.hom ≫ m.hom.left = N.hom ≫ (Pushforward.baseHom σ).left
      rw [reassoc_of% hk, ← hm, Over.comp_left]
    · change resOver hp (Pushforward.objHom τ) (SectionMap.directImageMap (Pushforward.comm τ) k hk) (SectionMap.directImageMap_hom (Pushforward.comm τ) k hk) ≫ φ.1 =
        resHom hp D.obj ((Scheme.Etale.pullback D.proj).obj N) ≫ Pushforward.objHom σ
      refine h₁.symm.trans ?_
      change resMap hp D.obj ((Scheme.Etale.pullback D.proj).map a) ≫ resHom hp D.obj ((Scheme.Etale.pullback D.proj).obj T) ≫ Pushforward.objHom σ = _
      rw [← Category.assoc, resMap_hom]

include hp H in
/-- **XIII 1.4**, dimension `≤ -1`: if `f` is proper, the direct image functor is faithful after every change of base. -/
theorem isFaithfulUnder_of_isProper (Hf : IsFaithfulUnder (f ≫ s) p) (Hg : IsFullUnder (f ≫ s) p) : IsFaithfulUnder s (Pushforward.proj' f p) := by
  refine IsFaithfulUnder.of_vertical (Pushforward.isFiberedInGroupoids hp) ?_
  intro A B m φ ψ hA hB hφ hψ D τ hD hτ
  change A.base ≅ B.base at m
  change Pushforward.baseHom φ = m.hom at hφ
  change Pushforward.baseHom ψ = m.hom at hψ
  have hAp : IsProper A.proj := MorphismProperty.of_isPullback (P := @IsProper) A.isPullback ‹_›
  let n := objBaseIso (f := f) (p := p) (A := A) (B := B) m
  have hn₁ : p.map (Pushforward.objHom φ) = n.hom := by
    have h₁ := map_objHom_eq m (𝟙 A) φ (by rw [Pushforward.id_base, Category.id_comp, hφ])
    rw [Pushforward.id_hom, p.map_id, Category.id_comp] at h₁
    exact h₁.symm
  have hn₂ : p.map (Pushforward.objHom ψ) = n.hom := by
    have h₁ := map_objHom_eq m (𝟙 A) ψ (by rw [Pushforward.id_base, Category.id_comp, hψ])
    rw [Pushforward.id_hom, p.map_id, Category.id_comp] at h₁
    exact h₁.symm
  have hsq := Pushforward.isPullback_hom τ
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app (homSheaf hp n.hom H)) := Scheme.isIso_etaleBaseChangeMap_of_isProper hsq _
  have hΘ : (homSectionMap hp n.hom (Pushforward.objHom τ)).IsInverseImage :=
    isInverseImage_homSectionMap hp (Pushforward.objHom τ) (f ≫ s) Hf Hg n (etale_obj_hom hA) (etale_obj_hom hB) (etaleOverBaseChange_obj hD)
  have hpush := SectionMap.IsInverseImage.pushSquare (A := homSheaf hp n.hom H) (A' := homSheaf hp (p.map (Pushforward.objHom τ) ≫ n.hom) H) hΘ hsq.w
  -- the sections given by `φ` and `ψ`
  let T := Scheme.Etale.top D.base.left
  let T₀ := Scheme.Etale.top A.base.left
  let φ₀ : (homPresheafOver hp n.hom).obj (op ((Scheme.Etale.pullback A.proj).obj T₀)) := ⟨resHom hp A.obj _ ≫ Pushforward.objHom φ, by rw [p.map_comp, hn₁]⟩
  let ψ₀ : (homPresheafOver hp n.hom).obj (op ((Scheme.Etale.pullback A.proj).obj T₀)) := ⟨resHom hp A.obj _ ≫ Pushforward.objHom ψ, by rw [p.map_comp, hn₂]⟩
  have hk₀ : (Pushforward.baseHom τ).left ≫ T₀.hom = T.hom ≫ (Pushforward.baseHom τ).left := (Category.comp_id _).trans (Category.id_comp _).symm
  have hτ' : Pushforward.objHom τ ≫ Pushforward.objHom φ = Pushforward.objHom τ ≫ Pushforward.objHom ψ := congrArg Pushforward.objHom hτ
  have heq : ((homSectionMap hp n.hom (Pushforward.objHom τ)).pushSquare hsq.w).app (W := T₀) (V := T) (Pushforward.baseHom τ).left hk₀ φ₀ =
      ((homSectionMap hp n.hom (Pushforward.objHom τ)).pushSquare hsq.w).app (W := T₀) (V := T) (Pushforward.baseHom τ).left hk₀ ψ₀ := by
    refine Subtype.ext ?_
    change resOver hp (Pushforward.objHom τ) _ _ ≫ resHom hp A.obj _ ≫ Pushforward.objHom φ = resOver hp (Pushforward.objHom τ) _ _ ≫ resHom hp A.obj _ ≫ Pushforward.objHom ψ
    rw [reassoc_of% resOver_hom hp (Pushforward.objHom τ), reassoc_of% resOver_hom hp (Pushforward.objHom τ), hτ']
  refine Pushforward.etaleLocally_of_restrict hp fun y ↦ ?_
  obtain ⟨W, b, v, hv, hb⟩ := hpush.eq_local T₀ φ₀ ψ₀ T (Pushforward.baseHom τ).left hk₀ heq y
  have hbW : b.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
  have h₁ : resHom hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ≫ Pushforward.objHom φ =
      resHom hp A.obj ((Scheme.Etale.pullback A.proj).obj W) ≫ Pushforward.objHom ψ := by
    have h₂ := congrArg Subtype.val hb
    change resMap hp A.obj _ ≫ resHom hp A.obj _ ≫ Pushforward.objHom φ = resMap hp A.obj _ ≫ resHom hp A.obj _ ≫ Pushforward.objHom ψ at h₂
    rw [reassoc_of% resMap_hom hp A.obj, reassoc_of% resMap_hom hp A.obj] at h₂
    exact h₂
  let N := (Scheme.Etale.pullback (Pushforward.baseHom τ).left).obj W
  have hv' : W.hom v = (Pushforward.baseHom τ).left y := by rw [← hbW]; exact hv
  obtain ⟨q, hq₁, hq₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := (Pushforward.baseHom τ).left) v y hv'
  refine ⟨N, q, hq₂, A.restrict hp W, A.restrictHom hp W, Pushforward.restrictOver hp τ (N := N) (pullback.fst W.hom (Pushforward.baseHom τ).left) pullback.condition,
    ?_, ?_, Pushforward.restrictOver_hom hp τ _ _⟩
  · have hW : Etale W.hom := W.prop
    change Etale (W.hom ≫ A.base.hom)
    have : Etale A.base.hom := hA
    infer_instance
  · refine Pushforward.hom_ext ?_ h₁
    rw [Pushforward.comp_base, Pushforward.comp_base, hφ, hψ]

include hp H in
/-- **XIII 1.4**, dimension `≤ 0`: let `f : X ⟶ Y` be proper. Then `(𝓕, f)` is cohomologically proper in dimension `≤ 0`, relative to any `S`, for every stack `𝓕`.
(Only the gluing of arrows is used. A stack is given by its extension `𝓕` to all `X`-schemes, see `SGA.SGA1.ExposeXIII.BigStack`; `𝓕` is fibred in groupoids. Its
sets of arrows are in the universe of the schemes.) -/
theorem isCohomologicallyProperStackLEZero_of_isProper (Hf : IsFaithfulUnder (f ≫ s) p) (Hg : IsFullUnder (f ≫ s) p) :
    IsCohomologicallyProperStackLEZero s f p :=
  ⟨isFaithfulUnder_of_isProper hp H Hf Hg, isFullUnder_of_isProper hp H Hf Hg⟩

end Proper

section Comp

variable {f : X ⟶ Y}

/-- A local property of the direct image gives a local property of `𝓕`. -/
lemma Pushforward.etaleLocally_obj {A : Pushforward f p} {P : ∀ D : Pushforward f p, (D ⟶ A) → Prop} {Q : ∀ t : 𝓕, (t ⟶ A.obj) → Prop}
    (h : EtaleLocally (Pushforward.proj' f p) A P) (hPQ : ∀ (D : Pushforward f p) (δ : D ⟶ A), P D δ → Q D.obj (Pushforward.objHom δ)) :
    EtaleLocally p A.obj Q := fun y ↦ by
  obtain ⟨D, δ, hδ, ⟨d, hd⟩, hP⟩ := h (A.proj y)
  have hsq := Pushforward.isPullback_hom δ
  have hδ' : Etale (Pushforward.baseHom δ).left := hδ
  refine ⟨D.obj, Pushforward.objHom δ, MorphismProperty.of_isPullback hsq.flip hδ', ?_, hPQ D δ hP⟩
  obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.proj) (g := (Pushforward.baseHom δ).left) y d hd.symm
  refine ⟨hsq.isoPullback.inv q, ?_⟩
  rw [← Scheme.Hom.comp_apply, hsq.isoPullback_inv_fst]
  exact hq

/-- The arrows of the direct image can be glued. -/
theorem IsEtalePrestack.pushforward (hp : p.IsFiberedInGroupoids) (H : IsEtalePrestack p) : IsEtalePrestack (Pushforward.proj' f p) where
  ext A B a b h hl := by
    change Pushforward.baseHom a = Pushforward.baseHom b at h
    refine Pushforward.hom_ext h (H.ext _ _ (Over.OverMorphism.ext (B.isPullback.hom_ext ?_ ?_))
      (Pushforward.etaleLocally_obj hl fun D δ hD ↦ congrArg Pushforward.objHom hD))
    · rw [Over.w, Over.w]
    · rw [Pushforward.comm a, Pushforward.comm b, h]
  glue A B b P α hP hb hc := by
    change A.base ⟶ B.base at b
    have hb' (D : Pushforward f p) (δ : D ⟶ A) (h : P D δ) : Pushforward.baseHom (α D δ h) = Pushforward.baseHom δ ≫ b := hb D δ h
    -- the map of the bases in `𝓕`
    let b' : p.obj A.obj ⟶ p.obj B.obj := Over.homMk (B.isPullback.lift (p.obj A.obj).hom (A.proj ≫ b.left) (by
      rw [Category.assoc, Over.w, A.isPullback.w])) (B.isPullback.lift_fst _ _ _)
    have hb₂ : b'.left ≫ B.proj = A.proj ≫ b.left := B.isPullback.lift_snd _ _ _
    have hmap (D : Pushforward f p) (δ : D ⟶ A) (h : P D δ) : p.map (Pushforward.objHom (α D δ h)) = p.map (Pushforward.objHom δ) ≫ b' := by
      refine Over.OverMorphism.ext (B.isPullback.hom_ext ?_ ?_)
      · rw [Over.w, Over.w]
      · rw [Pushforward.comm, hb', Over.comp_left, Over.comp_left, Category.assoc, hb₂, ← Category.assoc, ← Category.assoc, Pushforward.comm]
    -- the overlaps
    have key {D D' : Pushforward f p} (δ : D ⟶ A) (δ' : D' ⟶ A) (h : P D δ) (h' : P D' δ') {t : 𝓕} (k : t ⟶ D.obj) (k' : t ⟶ D'.obj)
        (hkk' : k ≫ Pushforward.objHom δ = k' ≫ Pushforward.objHom δ') :
        k ≫ Pushforward.objHom (α D δ h) = k' ≫ Pushforward.objHom (α D' δ' h') := by
      let W : Over Y := Over.mk (pullback.fst (Pushforward.baseHom δ).left (Pushforward.baseHom δ').left ≫ D.base.hom)
      let e₁ : W ⟶ D.base := Over.homMk (pullback.fst (Pushforward.baseHom δ).left (Pushforward.baseHom δ').left) rfl
      let e₂ : W ⟶ D'.base := Over.homMk (pullback.snd (Pushforward.baseHom δ).left (Pushforward.baseHom δ').left) (by
        change _ ≫ D'.base.hom = pullback.fst _ _ ≫ D.base.hom
        rw [← Over.w (Pushforward.baseHom δ'), ← Over.w (Pushforward.baseHom δ), pullback.condition_assoc])
      have he : e₁ ≫ Pushforward.baseHom δ = e₂ ≫ Pushforward.baseHom δ' := Over.OverMorphism.ext pullback.condition
      have hq := Pushforward.isFiberedInGroupoids (f := f) hp
      obtain ⟨E, i, ε, hε⟩ := exists_lift hq (x := D) e₁
      change E.base ≅ W at i
      change Pushforward.baseHom ε = i.hom ≫ e₁ at hε
      obtain ⟨ε', ⟨hε', hε''⟩, -⟩ := hq.unique_lift δ' (ε ≫ δ) (i.hom ≫ e₂) (by
        change (i.hom ≫ e₂) ≫ Pushforward.baseHom δ' = Pushforward.baseHom (ε ≫ δ)
        rw [Pushforward.comp_base, hε, Category.assoc, Category.assoc, he])
      change Pushforward.baseHom ε' = i.hom ≫ e₂ at hε'
      -- the map to the overlap
      have hi := isIso_left i
      have h₁ : ((p.map k).left ≫ D.proj) ≫ (Pushforward.baseHom δ).left = ((p.map k').left ≫ D'.proj) ≫ (Pushforward.baseHom δ').left := by
        have h₂ := congrArg (fun r ↦ (p.map r).left ≫ A.proj) hkk'
        simp only [p.map_comp, Over.comp_left, Category.assoc, Pushforward.comm] at h₂
        rw [Category.assoc, Category.assoc, h₂]
      let l : (p.obj t).left ⟶ E.base.left := pullback.lift _ _ h₁ ≫ i.inv.left
      have hi' : i.inv.left ≫ i.hom.left = 𝟙 _ := by
        rw [← Over.comp_left, i.inv_hom_id]
        rfl
      have hl₁ : l ≫ (Pushforward.baseHom ε).left = (p.map k).left ≫ D.proj := by
        rw [hε, Over.comp_left, Category.assoc, reassoc_of% hi']
        exact pullback.lift_fst _ _ _
      have hl₂ : l ≫ (Pushforward.baseHom ε').left = (p.map k').left ≫ D'.proj := by
        rw [hε', Over.comp_left, Category.assoc, reassoc_of% hi']
        exact pullback.lift_snd _ _ _
      have hsq := Pushforward.isPullback_hom ε
      let c : p.obj t ⟶ p.obj E.obj := Over.homMk (hsq.lift (p.map k).left l hl₁.symm) (by
        rw [← Over.w (p.map (Pushforward.objHom ε)), hsq.lift_fst_assoc, Over.w])
      obtain ⟨μ, ⟨hμ, hμ'⟩, -⟩ := hp.unique_lift (Pushforward.objHom ε) k c (Over.OverMorphism.ext (hsq.lift_fst _ _ _))
      have hμ'' : μ ≫ Pushforward.objHom ε' = k' := by
        refine hom_ext_of_groupoid hp (Pushforward.objHom δ') (Over.OverMorphism.ext (D'.isPullback.hom_ext ?_ ?_)) ?_
        · rw [Over.w, Over.w]
        · rw [p.map_comp, Over.comp_left, Category.assoc, Pushforward.comm, ← Category.assoc, hμ]
          exact (congrArg (· ≫ (Pushforward.baseHom ε').left) (hsq.lift_snd _ _ _)).trans hl₂
        · rw [Category.assoc, ← hkk', ← hμ', Category.assoc, ← Pushforward.comp_hom, ← Pushforward.comp_hom, hε'']
      have h₃ := congrArg Pushforward.objHom (hc D D' δ δ' h h' E ε ε' hε''.symm)
      rw [Pushforward.comp_hom, Pushforward.comp_hom] at h₃
      rw [← hμ', ← hμ'', Category.assoc, Category.assoc, h₃]
    let P' (t : 𝓕) (ρ : t ⟶ A.obj) : Prop := ∃ (D : Pushforward f p) (δ : D ⟶ A) (_ : P D δ) (k : t ⟶ D.obj), k ≫ Pushforward.objHom δ = ρ
    obtain ⟨β, hβ, hβ'⟩ := H.glue b' P' (fun t ρ h ↦ h.choose_spec.choose_spec.choose_spec.choose ≫ Pushforward.objHom (α _ _ h.choose_spec.choose_spec.choose))
      (Pushforward.etaleLocally_obj hP fun D δ h ↦ ⟨D, δ, h, 𝟙 _, Category.id_comp _⟩)
      (fun t ρ h ↦ by
        have h₁ := h.choose_spec.choose_spec.choose_spec.choose_spec
        rw [p.map_comp, hmap, ← Category.assoc, ← p.map_comp, h₁])
      (fun t t' ρ ρ' h h' s k k' hkk' ↦ by
        rw [← Category.assoc, ← Category.assoc]
        refine key _ _ _ _ _ _ ?_
        rw [Category.assoc, Category.assoc, h.choose_spec.choose_spec.choose_spec.choose_spec, h'.choose_spec.choose_spec.choose_spec.choose_spec, hkk'])
    refine ⟨Pushforward.Hom.mk (A := A) (B := B) b β (by rw [hβ, hb₂]), rfl, fun D δ h ↦ Pushforward.hom_ext (hb' D δ h).symm ?_⟩
    have h' : P' D.obj (Pushforward.objHom δ) := ⟨D, δ, h, 𝟙 _, Category.id_comp _⟩
    refine (hβ' _ _ h').trans ?_
    refine (key _ δ h'.choose_spec.choose_spec.choose h _ (𝟙 _) ?_).trans (Category.id_comp _)
    rw [Category.id_comp]
    exact h'.choose_spec.choose_spec.choose_spec.choose_spec

/-- **XIII 1.8**, dimension `≤ 0`: if `(𝓕, f)` is cohomologically proper in dimension `≤ 0`, relative to `S`, and `g` is proper, then `(𝓕, f ≫ g)` is
cohomologically proper in dimension `≤ 0`. (SGA supposes that `f` is quasi-compact and quasi-separated, and that `𝓕` is ind-finite; in dimension `≤ 0` this is not used.) -/
theorem IsCohomologicallyProperStackLEZero.comp_of_isProper (hp : p.IsFiberedInGroupoids) (H : IsEtalePrestack p) {sZ : Z ⟶ S} {g : Y ⟶ Z} [IsProper g]
    (h : IsCohomologicallyProperStackLEZero (g ≫ sZ) f p) : IsCohomologicallyProperStackLEZero sZ (f ≫ g) p := by
  obtain ⟨h₁, h₂⟩ := isCohomologicallyProperStackLEZero_of_isProper (f := g) (s := sZ) (Pushforward.isFiberedInGroupoids hp) (H.pushforward hp) h.1 h.2
  obtain ⟨e₁, e₂, -⟩ := Pushforward.transfer_comp (f := f) (p := p) (sZ := sZ) (g := g)
  exact ⟨e₁.1 h₁, e₂.1 h₂⟩

end Comp

end SGA.SGA1.ExposeXIII.BigStack
