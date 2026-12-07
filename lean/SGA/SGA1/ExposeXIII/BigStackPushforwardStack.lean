/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackProperLEOne

/-!
# SGA 1, Exposé XIII, 1.8 for stacks, in dimension `≤ 1`

* `IsEtaleStack.pushforward`: the direct image of a stack is a stack.
* `IsIndFiniteStack.pushforward`: the direct image of an ind-finite stack by a quasi-compact morphism is ind-finite.
* `IsCohomologicallyProperStackLEOne.comp_of_isProper`: XIII 1.8, if `(𝓕, f)` is cohomologically proper relative to `Y`.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y Z S : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} {f : X ⟶ Y}

section Effective

variable (hp : p.IsFiberedInGroupoids) {T : Over Y} {I : Type u} (x : I → Pushforward f p) (g : ∀ i, (x i).base ⟶ T)

/-- The inverse image of `T` on `X`. -/
abbrev pullT (f : X ⟶ Y) (T : Over Y) : Over X := Over.mk (pullback.fst f T.hom)

/-- The map from the base of `x i` to the inverse image of `T`. -/
def toPullT (i : I) : p.obj (x i).obj ⟶ pullT f T :=
  Over.homMk (pullback.lift (p.obj (x i).obj).hom ((x i).proj ≫ (g i).left) (by rw [Category.assoc, Over.w, (x i).isPullback.w])) (pullback.lift_fst _ _ _)

lemma toPullT_fst (i : I) : (toPullT x g i).left ≫ pullback.fst f T.hom = (p.obj (x i).obj).hom := pullback.lift_fst _ _ _

lemma toPullT_snd (i : I) : (toPullT x g i).left ≫ pullback.snd f T.hom = (x i).proj ≫ (g i).left := pullback.lift_snd _ _ _

lemma isPullback_toPullT (i : I) : IsPullback (toPullT x g i).left (x i).proj (pullback.snd f T.hom) (g i).left := by
  refine IsPullback.of_right (h₁₂ := pullback.fst f T.hom) (h₂₂ := T.hom) (v₁₃ := f) ?_ (toPullT_snd x g i) (IsPullback.of_hasPullback f T.hom)
  rw [toPullT_fst, Over.w]
  exact (x i).isPullback

lemma map_objHom_toPullT {D : Pushforward f p} {i j : I} (a : D ⟶ x i) (b : D ⟶ x j) (h : Pushforward.baseHom a ≫ g i = Pushforward.baseHom b ≫ g j) :
    p.map (Pushforward.objHom a) ≫ toPullT x g i = p.map (Pushforward.objHom b) ≫ toPullT x g j := by
  have h' : (Pushforward.baseHom a).left ≫ (g i).left = (Pushforward.baseHom b).left ≫ (g j).left := congrArg (fun r ↦ r.left) h
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, toPullT_fst, toPullT_fst, Over.w, Over.w]
  · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, toPullT_snd, toPullT_snd, reassoc_of% Pushforward.comm a, reassoc_of% Pushforward.comm b, h']

include hp in
/-- The map between the bases of the objects of `𝓕`, for an arrow of the direct image. -/
lemma exists_objLift {D A : Pushforward f p} (ε : D ⟶ A) {t : 𝓕} (α : t ⟶ A.obj) (c : (p.obj t).left ⟶ D.base.left)
    (h : (p.map α).left ≫ A.proj = c ≫ (Pushforward.baseHom ε).left) : ∃ κ : t ⟶ D.obj, κ ≫ Pushforward.objHom ε = α ∧ (p.map κ).left ≫ D.proj = c := by
  have hsq := Pushforward.isPullback_hom ε
  let b : p.obj t ⟶ p.obj D.obj := Over.homMk (hsq.lift _ _ h) (by rw [← Over.w (p.map (Pushforward.objHom ε)), hsq.lift_fst_assoc, Over.w])
  obtain ⟨κ, ⟨hκ, hκ'⟩, -⟩ := hp.unique_lift (Pushforward.objHom ε) α b (Over.OverMorphism.ext (hsq.lift_fst _ _ _))
  exact ⟨κ, hκ', by rw [hκ]; exact hsq.lift_snd _ _ _⟩

include hp in
/-- Two arrows to the object of an object of the direct image are equal, if they agree after an arrow and on the base. -/
lemma objHom_ext {D A : Pushforward f p} (ε : D ⟶ A) {t : 𝓕} {κ κ' : t ⟶ D.obj} (h : κ ≫ Pushforward.objHom ε = κ' ≫ Pushforward.objHom ε)
    (hb : (p.map κ).left ≫ D.proj = (p.map κ').left ≫ D.proj) : κ = κ' := by
  refine hom_ext_of_groupoid hp (Pushforward.objHom ε) (Over.OverMorphism.ext ((Pushforward.isPullback_hom ε).hom_ext ?_ hb)) h
  rw [← Over.comp_left, ← Over.comp_left, ← p.map_comp, ← p.map_comp, h]

end Effective

set_option maxHeartbeats 1000000 in
/-- The direct image of a stack is a stack. -/
theorem IsEtaleStack.pushforward (hp : p.IsFiberedInGroupoids) (H : IsEtaleStack p) : IsEtaleStack (Pushforward.proj' f p) where
  toIsEtalePrestack := H.toIsEtalePrestack.pushforward hp
  effective T I x g hg hcov R hbase hexists hunique hrefl hsymm htrans hprecomp := by
    have hq : (Pushforward.proj' f p).IsFiberedInGroupoids := Pushforward.isFiberedInGroupoids hp
    -- the product of two objects
    have hprod (i j : I) : ∃ (E : Pushforward f p) (ε : E ⟶ x i) (ε' : E ⟶ x j), R E i j ε ε' ∧
        ∀ {W : Scheme.{u}} (a : W ⟶ (x i).base.left) (b : W ⟶ (x j).base.left), a ≫ (g i).left = b ≫ (g j).left →
          ∃! c : W ⟶ E.base.left, c ≫ (Pushforward.baseHom ε).left = a ∧ c ≫ (Pushforward.baseHom ε').left = b := by
      let W₀ : Over Y := Over.mk (pullback.fst (g i).left (g j).left ≫ (x i).base.hom)
      let a₀ : W₀ ⟶ (x i).base := Over.homMk (pullback.fst (g i).left (g j).left) rfl
      let b₀ : W₀ ⟶ (x j).base := Over.homMk (pullback.snd (g i).left (g j).left) (by
        have h₁ : (g i).left ≫ T.hom = (x i).base.hom := Over.w (g i)
        have h₂ : (g j).left ≫ T.hom = (x j).base.hom := Over.w (g j)
        change pullback.snd (g i).left (g j).left ≫ (x j).base.hom = pullback.fst (g i).left (g j).left ≫ (x i).base.hom
        exact (congrArg (pullback.snd (g i).left (g j).left ≫ ·) h₂.symm).trans
          (pullback.condition_assoc T.hom |>.symm.trans (congrArg (pullback.fst (g i).left (g j).left ≫ ·) h₁)))
      have hab : a₀ ≫ g i = b₀ ≫ g j := Over.OverMorphism.ext pullback.condition
      obtain ⟨E, e, ε, hε⟩ := exists_lift hq (x := x i) a₀
      change E.base ≅ W₀ at e
      change Pushforward.baseHom ε = e.hom ≫ a₀ at hε
      obtain ⟨ε', hε', hR⟩ := hexists E i j ε (e.hom ≫ b₀) (by
        change Pushforward.baseHom ε ≫ g i = (e.hom ≫ b₀) ≫ g j
        rw [hε, Category.assoc, hab, Category.assoc])
      change Pushforward.baseHom ε' = e.hom ≫ b₀ at hε'
      have he := isIso_left e
      have hee : e.inv.left ≫ e.hom.left = 𝟙 _ := by
        rw [← Over.comp_left, e.inv_hom_id]
        rfl
      refine ⟨E, ε, ε', hR, fun {W} a b h ↦ ⟨pullback.lift a b h ≫ e.inv.left, ⟨?_, ?_⟩, ?_⟩⟩
      · rw [hε, Over.comp_left, Category.assoc, reassoc_of% hee]
        exact pullback.lift_fst _ _ _
      · rw [hε', Over.comp_left, Category.assoc, reassoc_of% hee]
        exact pullback.lift_snd _ _ _
      · rintro c ⟨h₁, h₂⟩
        rw [← cancel_mono e.hom.left, Category.assoc, hee]
        refine Eq.trans ?_ (Category.comp_id (pullback.lift a b h)).symm
        refine pullback.hom_ext ?_ ?_
        · rw [pullback.lift_fst, Category.assoc, ← h₁, hε]
          rfl
        · rw [pullback.lift_snd, Category.assoc, ← h₂, hε']
          rfl
    choose E ε ε' hR hE using hprod
    -- two related arrows go through the product
    have key {D : Pushforward f p} {i j : I} (a : D ⟶ x i) (b : D ⟶ x j) (h : R D i j a b) : ∃ κ : D ⟶ E i j, κ ≫ ε i j = a ∧ κ ≫ ε' i j = b := by
      have hb : (Pushforward.baseHom a).left ≫ (g i).left = (Pushforward.baseHom b).left ≫ (g j).left := congrArg (fun r ↦ r.left) (hbase _ _ _ _ _ h)
      obtain ⟨c, ⟨hc, hc'⟩, -⟩ := hE i j _ _ hb
      let c' : D.base ⟶ (E i j).base := Over.homMk c (by rw [← Over.w (Pushforward.baseHom (ε i j)), reassoc_of% hc, Over.w])
      obtain ⟨κ, ⟨hκ, hκ'⟩, -⟩ := hq.unique_lift (ε i j) a c' (Over.OverMorphism.ext hc)
      change Pushforward.baseHom κ = c' at hκ
      have h₁ := hprecomp _ _ κ _ _ _ _ (hR i j)
      rw [hκ'] at h₁
      refine ⟨κ, hκ', hunique _ _ _ _ _ _ h₁ h (Over.OverMorphism.ext ?_)⟩
      change (Pushforward.baseHom (κ ≫ ε' i j)).left = (Pushforward.baseHom b).left
      rw [Pushforward.comp_base, hκ, ← hc']
      rfl
    let R' (t : 𝓕) (i j : I) (α : t ⟶ (x i).obj) (β : t ⟶ (x j).obj) : Prop :=
      ∃ κ : t ⟶ (E i j).obj, κ ≫ Pushforward.objHom (ε i j) = α ∧ κ ≫ Pushforward.objHom (ε' i j) = β
    have hbε (i j : I) : Pushforward.baseHom (ε i j) ≫ g i = Pushforward.baseHom (ε' i j) ≫ g j := hbase _ _ _ _ _ (hR i j)
    -- the base map of an arrow to the product
    have hproj {t : 𝓕} {i j : I} (κ : t ⟶ (E i j).obj) : ((p.map κ).left ≫ (E i j).proj) ≫ (Pushforward.baseHom (ε i j)).left =
        (p.map (κ ≫ Pushforward.objHom (ε i j))).left ≫ (x i).proj ∧ ((p.map κ).left ≫ (E i j).proj) ≫ (Pushforward.baseHom (ε' i j)).left =
        (p.map (κ ≫ Pushforward.objHom (ε' i j))).left ≫ (x j).proj := by
      rw [p.map_comp, p.map_comp, Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Pushforward.comm, Pushforward.comm]
      exact ⟨rfl, rfl⟩
    obtain ⟨x₀, e₀, α₀, h₁, h₂⟩ := H.effective (T := pullT f T) (fun i ↦ (x i).obj) (toPullT x g)
      (fun i ↦ MorphismProperty.of_isPullback (isPullback_toPullT x g i).flip (hg i))
      (fun y ↦ by
        obtain ⟨i, q, hq⟩ := hcov (pullback.snd f T.hom y)
        obtain ⟨r, hr, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f T.hom) (g := (g i).left) y q hq.symm
        refine ⟨i, (isPullback_toPullT x g i).isoPullback.inv r, ?_⟩
        rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
        exact hr)
      R' (fun t i j α β ⟨κ, hκ, hκ'⟩ ↦ by
        rw [← hκ, ← hκ', p.map_comp, p.map_comp, Category.assoc, Category.assoc, map_objHom_toPullT x g _ _ (hbε i j)])
      (fun t i j α c h ↦ by
        have h' : ((p.map α).left ≫ (x i).proj) ≫ (g i).left = (c.left ≫ (x j).proj) ≫ (g j).left := by
          have h₃ := congrArg (fun r ↦ r.left ≫ pullback.snd f T.hom) h
          simp only [Over.comp_left, Category.assoc, toPullT_snd] at h₃
          rw [Category.assoc, Category.assoc, h₃]
        obtain ⟨d, ⟨hd, hd'⟩, -⟩ := hE i j _ _ h'
        obtain ⟨κ, hκ, hκd⟩ := exists_objLift hp (ε i j) α d hd.symm
        refine ⟨κ ≫ Pushforward.objHom (ε' i j), Over.OverMorphism.ext ((x j).isPullback.hom_ext ?_ ?_), κ, hκ, rfl⟩
        · rw [Over.w, Over.w]
        · rw [← (hproj κ).2, hκd, hd'])
      (fun t i j α β β' ⟨κ, hκ, hκ'⟩ ⟨κ₁, hκ₁, hκ₁'⟩ hb ↦ by
        have h₃ : κ = κ₁ := by
          refine objHom_ext hp (ε i j) (hκ.trans hκ₁.symm) ?_
          have h₄ : ((p.map α).left ≫ (x i).proj) ≫ (g i).left = ((p.map β).left ≫ (x j).proj) ≫ (g j).left := by
            rw [← hκ, ← hκ', ← (hproj κ).1, ← (hproj κ).2, Category.assoc, Category.assoc]
            exact congrArg ((p.map κ).left ≫ (E i j).proj ≫ ·) (congrArg (fun r ↦ r.left) (hbε i j))
          refine (hE i j _ _ h₄).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
          · rw [(hproj κ).1, hκ]
          · rw [(hproj κ).2, hκ']
          · rw [(hproj κ₁).1, hκ₁]
          · rw [(hproj κ₁).2, hκ₁', hb]
        rw [← hκ', ← hκ₁', h₃])
      (fun t i α ↦ by
        obtain ⟨κ, h₃, h₄⟩ := key (𝟙 (x i)) (𝟙 (x i)) (hrefl _ _ _)
        refine ⟨α ≫ Pushforward.objHom κ, ?_, ?_⟩
        · rw [Category.assoc, ← Pushforward.comp_hom, h₃, Pushforward.id_hom, Category.comp_id]
        · rw [Category.assoc, ← Pushforward.comp_hom, h₄, Pushforward.id_hom, Category.comp_id])
      (fun t i j α β ⟨κ, hκ, hκ'⟩ ↦ by
        obtain ⟨κ₀, h₃, h₄⟩ := key (ε' i j) (ε i j) (hsymm _ _ _ _ _ (hR i j))
        refine ⟨κ ≫ Pushforward.objHom κ₀, ?_, ?_⟩
        · rw [Category.assoc, ← Pushforward.comp_hom, h₃, hκ']
        · rw [Category.assoc, ← Pushforward.comp_hom, h₄, hκ])
      (fun t i j k α β γ ⟨κ, hκ, hκ'⟩ ⟨κ₁, hκ₁, hκ₁'⟩ ↦ by
        -- the product of the two products over `x j`
        let W₀ : Over Y := Over.mk (pullback.fst (Pushforward.baseHom (ε' i j)).left (Pushforward.baseHom (ε j k)).left ≫ (E i j).base.hom)
        let a₀ : W₀ ⟶ (E i j).base := Over.homMk (pullback.fst _ _) rfl
        let b₀ : W₀ ⟶ (E j k).base := Over.homMk (pullback.snd (Pushforward.baseHom (ε' i j)).left (Pushforward.baseHom (ε j k)).left) (by
          change pullback.snd _ _ ≫ (E j k).base.hom = pullback.fst _ _ ≫ (E i j).base.hom
          rw [← Over.w (Pushforward.baseHom (ε j k)), ← pullback.condition_assoc, Over.w])
        have hab : a₀ ≫ Pushforward.baseHom (ε' i j) = b₀ ≫ Pushforward.baseHom (ε j k) := Over.OverMorphism.ext pullback.condition
        obtain ⟨D, e, a, ha⟩ := exists_lift hq (x := E i j) a₀
        change D.base ≅ W₀ at e
        change Pushforward.baseHom a = e.hom ≫ a₀ at ha
        obtain ⟨b, ⟨hb, hb'⟩, -⟩ := hq.unique_lift (ε j k) (a ≫ ε' i j) (e.hom ≫ b₀) (by
          change (e.hom ≫ b₀) ≫ Pushforward.baseHom (ε j k) = Pushforward.baseHom (a ≫ ε' i j)
          rw [Pushforward.comp_base, ha, Category.assoc, Category.assoc, hab])
        have hRD := htrans _ _ _ _ _ _ _ (hprecomp _ _ a _ _ _ _ (hR i j)) (by rw [← hb']; exact hprecomp _ _ b _ _ _ _ (hR j k))
        obtain ⟨κ₀, h₃, h₄⟩ := key _ _ hRD
        -- the map to the product
        have he := isIso_left e
        have hee : e.inv.left ≫ e.hom.left = 𝟙 _ := by
          rw [← Over.comp_left, e.inv_hom_id]
          rfl
        have h₅ : ((p.map κ).left ≫ (E i j).proj) ≫ (Pushforward.baseHom (ε' i j)).left =
            ((p.map κ₁).left ≫ (E j k).proj) ≫ (Pushforward.baseHom (ε j k)).left := by
          rw [(hproj κ).2, (hproj κ₁).1, hκ', hκ₁]
        obtain ⟨μ, hμ, hμ'⟩ := exists_objLift hp a κ (pullback.lift _ _ h₅ ≫ e.inv.left) (by
          rw [ha, Over.comp_left, Category.assoc, reassoc_of% hee]
          exact (pullback.lift_fst _ _ _).symm)
        have hμ₁ : μ ≫ Pushforward.objHom b = κ₁ := by
          refine objHom_ext hp (ε j k) ?_ ?_
          · have h₆ : Pushforward.objHom b ≫ Pushforward.objHom (ε j k) = Pushforward.objHom a ≫ Pushforward.objHom (ε' i j) := congrArg Pushforward.objHom hb'
            rw [Category.assoc, h₆, reassoc_of% hμ, hκ', hκ₁]
          · have hb₁ : Pushforward.baseHom b = e.hom ≫ b₀ := hb
            rw [p.map_comp, Over.comp_left, Category.assoc, Pushforward.comm, ← Category.assoc, hμ', hb₁, Over.comp_left, Category.assoc, reassoc_of% hee]
            exact pullback.lift_snd _ _ _
        refine ⟨μ ≫ Pushforward.objHom κ₀, ?_, ?_⟩
        · rw [Category.assoc, ← Pushforward.comp_hom, h₃, Pushforward.comp_hom, reassoc_of% hμ, hκ]
        · rw [Category.assoc, ← Pushforward.comp_hom, h₄, Pushforward.comp_hom, reassoc_of% hμ₁, hκ₁'])
      (fun t t' κ i j α β ⟨κ₁, h₃, h₄⟩ ↦ ⟨κ ≫ κ₁, by rw [Category.assoc, h₃], by rw [Category.assoc, h₄]⟩)
    -- the object of the direct image
    have he₀ := isIso_left e₀
    have hA : IsPullback (p.obj x₀).hom (e₀.hom.left ≫ pullback.snd f T.hom) f T.hom := by
      have h₃ : e₀.hom.left ≫ pullback.fst f T.hom = (p.obj x₀).hom := Over.w e₀.hom
      rw [← h₃]
      exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, Category.assoc, pullback.condition]⟩ (asIso e₀.hom.left) rfl rfl
    let A : Pushforward f p := ⟨T, x₀, _, hA⟩
    refine ⟨A, Iso.refl T, fun i ↦ Pushforward.Hom.mk (A := x i) (B := A) (g i) (α₀ i) ?_, fun i ↦ Category.comp_id (g i), fun t i j β γ h ↦ ?_⟩
    · change (p.map (α₀ i)).left ≫ e₀.hom.left ≫ pullback.snd f T.hom = _
      rw [← Category.assoc, ← Over.comp_left, h₁, toPullT_snd]
    · obtain ⟨κ, h₃, h₄⟩ := key β γ h
      refine Pushforward.hom_ext (hbase _ _ _ _ _ h) ?_
      refine h₂ t.obj i j (Pushforward.objHom β) (Pushforward.objHom γ) ⟨Pushforward.objHom κ, ?_, ?_⟩
      · rw [← Pushforward.comp_hom, h₃]
      · rw [← Pushforward.comp_hom, h₄]

section IndFinite

variable {hp : p.IsFiberedInGroupoids}

/-- The automorphisms of an object of the direct image, as automorphisms of the object of `𝓕`. -/
def Pushforward.vertEndObj (A : Pushforward f p) : VertEnd (Pushforward.isFiberedInGroupoids (f := f) hp) A →* VertEnd hp A.obj :=
  MonoidHom.mk' (fun α ↦ ⟨Pushforward.objHom α.1, by
    have h₁ : Pushforward.baseHom α.1 = 𝟙 A.base := α.2
    refine Over.OverMorphism.ext (A.isPullback.hom_ext ?_ ?_)
    · rw [Over.w, Over.id_left, Category.id_comp]
    · rw [Pushforward.comm, h₁, Over.id_left, Over.id_left, Category.id_comp, Category.comp_id]⟩) fun _ _ ↦ rfl

lemma Pushforward.vertEndObj_injective (A : Pushforward f p) : Function.Injective (Pushforward.vertEndObj (hp := hp) A) := fun α β h ↦
  VertEnd.ext (Pushforward.hom_ext (α.2.trans β.2.symm) (congrArg Subtype.val h))

lemma Pushforward.vertEndObj_pull {A B : Pushforward f p} (a : B ⟶ A) (α : VertEnd (Pushforward.isFiberedInGroupoids (f := f) hp) A) :
    Pushforward.vertEndObj B (VertEnd.pull a α) = VertEnd.pull (hp := hp) (Pushforward.objHom a) (Pushforward.vertEndObj A α) :=
  VertEnd.ext_of_comp (m := Pushforward.objHom a) ((congrArg Pushforward.objHom (VertEnd.pull_comp a α)).trans
    (VertEnd.pull_comp (hp := hp) (Pushforward.objHom a) (Pushforward.vertEndObj A α)).symm)

/-- The direct image of an ind-finite stack by a quasi-compact morphism is ind-finite. -/
theorem IsIndFiniteStack.pushforward [QuasiCompact f] (H : IsEtalePrestack p) (h : IsIndFiniteStack hp) :
    IsIndFiniteStack (Pushforward.isFiberedInGroupoids (f := f) hp) := by
  intro A hA s hs y
  have hA' : Etale A.base.hom := hA
  have hAq : QuasiCompact A.proj := MorphismProperty.of_isPullback (P := @QuasiCompact) A.isPullback ‹_›
  have hfin := (h.isIndFiniteGroup hp (etale_obj_hom hA')).pushforward (isSheaf_autGroup hp H A.obj) A.proj
  let O (V : A.base.left.Etale) := (Scheme.Etale.pullback A.proj).obj V
  let Top := Scheme.Etale.top A.base.left
  let θ (α : VertEnd (Pushforward.isFiberedInGroupoids (f := f) hp) A) : VertEnd hp (res hp A.obj (O Top)) :=
    VertEnd.pull (resHom hp A.obj (O Top)) (Pushforward.vertEndObj A α)
  obtain ⟨V, a, ⟨v, hv⟩, hV⟩ := hfin Top (θ '' s) (hs.image θ) y
  let D := A.restrict hp V
  have hVe : Etale V.hom := V.prop
  refine ⟨D, A.restrictHom hp V, hVe, ⟨v, ?_⟩, ?_⟩
  · have ha : a.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
    change V.hom v = y
    rw [← ha]
    exact hv
  · have h₁ : (Subgroup.closure (VertEnd.pull (hp := Pushforward.isFiberedInGroupoids (f := f) hp) (A.restrictHom hp V) '' s)).map
        (Pushforward.vertEndObj (hp := hp) D) = Subgroup.closure (VertEnd.pull (hp := hp) (resMap hp A.obj ((Scheme.Etale.pullback A.proj).map a)) '' (θ '' s)) := by
      rw [MonoidHom.map_closure, Set.image_image, Set.image_image]
      refine congrArg Subgroup.closure (Set.image_congr fun α _ ↦ ?_)
      refine (Pushforward.vertEndObj_pull (A.restrictHom hp V) α).trans ?_
      rw [VertEnd.pull_pull, resMap_hom]
      rfl
    have h₂ : Finite ((Subgroup.closure (VertEnd.pull (hp := Pushforward.isFiberedInGroupoids (f := f) hp) (A.restrictHom hp V) '' s)).map
        (Pushforward.vertEndObj (hp := hp) D)) := by
      rw [h₁]
      exact hV
    exact Finite.of_equiv _ (Subgroup.equivMapOfInjective _ _ (Pushforward.vertEndObj_injective (hp := hp) D)).symm.toEquiv

/-- **XIII 1.8** in dimension `≤ 1`: let `f` be quasi-compact, `g` proper, and `𝓕` an ind-finite stack. If `(𝓕, f)` is cohomologically proper in dimension `≤ 1` relative
to `Y`, then `(𝓕, f ≫ g)` is so relative to any `S`. (In SGA, the hypothesis and the conclusion are both relative to `S`. Here the hypothesis is relative to `Y`, which
is stronger. SGA also supposes that `f` is quasi-separated.) -/
theorem IsCohomologicallyProperStackLEOne.comp_of_isProper [QuasiCompact f] (H : IsEtaleStack p) (hfin : IsIndFiniteStack hp) {sZ : Z ⟶ S} {g : Y ⟶ Z} [IsProper g]
    (h : IsCohomologicallyProperStackLEOne (𝟙 Y) f p) : IsCohomologicallyProperStackLEOne sZ (f ≫ g) p :=
  isCohomologicallyProperStackLEOne_comp_iff.1 (isCohomologicallyProperStackLEOne_of_isProper (H.pushforward hp) h.1 h.2.1 h.2.2
    (hfin.pushforward (f := f) H.toIsEtalePrestack))

end IndFinite

end SGA.SGA1.ExposeXIII.BigStack
