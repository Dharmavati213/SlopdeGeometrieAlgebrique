/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackProperLEOneLocal

/-!
# SGA 1, Exposé XIII, 1.4 for stacks, in dimension `≤ 1`

Let `f : X ⟶ Y` be proper, and `𝓕` an ind-finite stack which comes from the étale site of `X`.

* `isEssSurjUnder_of_isProper`: an object over a base change of `f` comes locally, on the base, from an object over the inverse image of an étale `Y`-scheme.
* `isCohomologicallyProperStackLEOne_of_isProper`: so `(𝓕, f)` is cohomologically proper in dimension `≤ 1`.

The proof has two steps. First, proper base change for the sheaf of classes of objects gives objects over an étale covering of `X ×_Y Z₁`, where `Z₁` is étale over `Y`
and affine, which are locally isomorphic to each other and to the given object. Then `exists_hom_of_isLocallyIso` applies to the restriction of the stack to `X ×_Y Z₁`.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y S : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} {hp : p.IsFiberedInGroupoids}

section Restrict

variable {X₁ : Scheme.{u}} {e : X₁ ⟶ X}

/-- The automorphisms of an object of the restriction, as automorphisms of the object. -/
def Restrict.vertEndObj (A : Restrict e p) : VertEnd (Restrict.isFiberedInGroupoids (e := e) hp) A →* VertEnd hp A.obj :=
  MonoidHom.mk' (fun α ↦ ⟨Restrict.objHom α.1, (Restrict.map_eq_of_map_eq (α.2.trans ((Restrict.proj' e p).map_id A).symm)).trans (p.map_id A.obj)⟩)
    fun _ _ ↦ rfl

lemma Restrict.vertEndObj_injective (A : Restrict e p) : Function.Injective (Restrict.vertEndObj (hp := hp) A) := fun _ _ h ↦
  VertEnd.ext (Restrict.hom_ext (congrArg Subtype.val h))

lemma Restrict.vertEndObj_pull {A B : Restrict e p} (a : B ⟶ A) (α : VertEnd (Restrict.isFiberedInGroupoids (e := e) hp) A) :
    Restrict.vertEndObj B (VertEnd.pull a α) = VertEnd.pull (hp := hp) (Restrict.objHom a) (Restrict.vertEndObj A α) :=
  VertEnd.ext_of_comp (m := Restrict.objHom a) ((congrArg Restrict.objHom (VertEnd.pull_comp a α)).trans
    (VertEnd.pull_comp (hp := hp) (Restrict.objHom a) (Restrict.vertEndObj A α)).symm)

/-- The restriction of an ind-finite stack to an étale scheme is ind-finite. -/
theorem IsIndFiniteStack.restrict [Etale e] (h : IsIndFiniteStack hp) : IsIndFiniteStack (Restrict.isFiberedInGroupoids (e := e) hp) := by
  intro A hA s hs
  refine Restrict.etaleLocally (h A.obj (Restrict.etale_hom hA) (Restrict.vertEndObj A '' s) (hs.image _)) fun t ρ hfin ↦ ?_
  have h₁ : (Subgroup.closure (VertEnd.pull (hp := Restrict.isFiberedInGroupoids (e := e) hp) (A.overHom ρ) '' s)).map (Restrict.vertEndObj (A.overObj ρ)) =
      Subgroup.closure (VertEnd.pull (hp := hp) ρ '' (Restrict.vertEndObj A '' s)) := by
    rw [MonoidHom.map_closure, Set.image_image, Set.image_image]
    exact congrArg Subgroup.closure (Set.image_congr fun α _ ↦ Restrict.vertEndObj_pull (A.overHom ρ) α)
  have h₂ : Finite ((Subgroup.closure (VertEnd.pull (hp := Restrict.isFiberedInGroupoids (e := e) hp) (A.overHom ρ) '' s)).map
      (Restrict.vertEndObj (hp := hp) (A.overObj ρ))) := by
    rw [h₁]
    exact hfin
  exact Finite.of_equiv _ (Subgroup.equivMapOfInjective _ _ (Restrict.vertEndObj_injective (hp := hp) (A.overObj ρ))).symm.toEquiv

variable {Y₁ : Scheme.{u}} {f : X ⟶ Y} {f₁ : X₁ ⟶ Y₁} {ζ : Y₁ ⟶ Y} (hsq : IsPullback e f₁ f ζ)

/-- An object of the direct image of the restriction, as an object of the direct image. -/
abbrev Pushforward.unrestrict (A : Pushforward f₁ (Restrict.proj' e p)) : Pushforward f p :=
  ⟨Over.mk (A.base.hom ≫ ζ), A.obj.obj, A.proj, by
    have h₁ : IsPullback A.obj.map A.proj f₁ A.base.hom := A.isPullback
    have h₂ := h₁.paste_horiz hsq
    rwa [A.obj.w] at h₂⟩

/-- An arrow of the direct image of the restriction, as an arrow of the direct image. -/
abbrev Pushforward.unrestrictMap {A B : Pushforward f₁ (Restrict.proj' e p)} (a : A ⟶ B) : unrestrict hsq A ⟶ unrestrict hsq B :=
  Pushforward.Hom.mk (A := unrestrict hsq A) (B := unrestrict hsq B)
    (Over.homMk (U := Over.mk (A.base.hom ≫ ζ)) (V := Over.mk (B.base.hom ≫ ζ)) (Pushforward.baseHom a).left (by
      change (Pushforward.baseHom a).left ≫ B.base.hom ≫ ζ = A.base.hom ≫ ζ
      rw [← Category.assoc, Over.w])) (Restrict.objHom (Pushforward.objHom a)) (Pushforward.comm a)

end Restrict

section DescentFamily

variable {B : X.Etale} (F : DescentFamily (trivialDecoration p) B)

/-- A member of a family of objects over `B`, as an object of the restriction to `B`. -/
def DescentFamily.zr (j : F.J) : EtObj (Restrict.proj' B.hom p) where
  obj := ⟨(F.z j).obj, (F.m j).left, Over.w (F.m j)⟩
  etale := etale_over_left (etale_overOf B) (F.z j).etale (F.m j)

/-- Locally isomorphic objects over a covering have a coproduct which is locally isomorphic to itself. -/
theorem DescentFamily.exists_isLocallyIso (H : IsEtaleStack p) : ∃ (x : EtObj (Restrict.proj' B.hom p)) (_ : ∀ j, (F.zr j).obj ⟶ x.obj),
    Surjective ((Restrict.proj' B.hom p).obj x.obj).hom ∧ IsLocallyIso x := by
  obtain ⟨x, a, ha⟩ := exists_coproduct (Restrict.isEtaleStack (e := B.hom) H) F.zr
  let q := Restrict.proj' B.hom p
  have hBe : Etale B.hom := B.prop
  refine ⟨x, a, ⟨fun y ↦ ?_⟩, fun T hT n n' y ↦ ?_⟩
  · obtain ⟨j, u, hu⟩ := F.covers y
    refine ⟨(q.map (a j)).left u, ?_⟩
    have h₁ : (q.map (a j)).left ≫ (q.obj x.obj).hom = (F.m j).left := Over.w (q.map (a j))
    rw [← Scheme.Hom.comp_apply, h₁]
    exact hu
  · -- the part of `T` over two members of the family
    obtain ⟨i, u, hu⟩ := ha (n.left y)
    obtain ⟨j, v, hv⟩ := ha (n'.left y)
    have hi : Etale (q.map (a i)).left := etale_map_left (F.zr i).etale x.etale (a i)
    have hj : Etale (q.map (a j)).left := etale_map_left (F.zr j).etale x.etale (a j)
    let π₁ := pullback.fst n.left (q.map (a i)).left
    let π₂ := pullback.fst (π₁ ≫ n'.left) (q.map (a j)).left
    obtain ⟨y₁, hy₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := n.left) (g := (q.map (a i)).left) y u hu.symm
    have hy₁' : π₁ y₁ = y := hy₁
    obtain ⟨y₂, hy₂, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π₁ ≫ n'.left) (g := (q.map (a j)).left) y₁ v (by
      rw [Scheme.Hom.comp_apply, hy₁', hv])
    have hy₂' : π₂ y₂ = y₁ := hy₂
    let T₂ : Over (B.left : Scheme.{u}) := Over.mk ((π₂ ≫ π₁) ≫ T.hom)
    let π : T₂ ⟶ T := Over.homMk (π₂ ≫ π₁) rfl
    let ui : T₂ ⟶ q.obj (F.zr i).obj := Over.homMk (π₂ ≫ pullback.snd n.left (q.map (a i)).left) (by
      change (π₂ ≫ pullback.snd n.left (q.map (a i)).left) ≫ (q.obj (F.zr i).obj).hom = (π₂ ≫ π₁) ≫ T.hom
      rw [← Over.w (q.map (a i)), ← Over.w n, Category.assoc, ← pullback.condition_assoc, Category.assoc])
    let uj : T₂ ⟶ q.obj (F.zr j).obj := Over.homMk (pullback.snd (π₁ ≫ n'.left) (q.map (a j)).left) (by
      change pullback.snd (π₁ ≫ n'.left) (q.map (a j)).left ≫ (q.obj (F.zr j).obj).hom = (π₂ ≫ π₁) ≫ T.hom
      rw [← Over.w (q.map (a j)), ← Over.w n', ← pullback.condition_assoc, Category.assoc, Category.assoc])
    have hui : π ≫ n = ui ≫ q.map (a i) := Over.OverMorphism.ext (by
      change (π₂ ≫ π₁) ≫ n.left = (π₂ ≫ pullback.snd n.left (q.map (a i)).left) ≫ (q.map (a i)).left
      rw [Category.assoc, Category.assoc, pullback.condition])
    have huj : π ≫ n' = uj ≫ q.map (a j) := Over.OverMorphism.ext (by
      change (π₂ ≫ π₁) ≫ n'.left = pullback.snd (π₁ ≫ n'.left) (q.map (a j)).left ≫ (q.map (a j)).left
      rw [← pullback.condition, Category.assoc])
    have hT₂ : Etale T₂.hom := by
      have h₁ : Etale π₁ := inferInstance
      have h₂ : Etale π₂ := inferInstance
      change Etale ((π₂ ≫ π₁) ≫ T.hom)
      infer_instance
    -- the same as an `X`-scheme
    let TX : Over X := Over.mk (T₂.hom ≫ B.hom)
    have hTX : Etale TX.hom := by
      change Etale (T₂.hom ≫ B.hom)
      infer_instance
    have wi : ui.left ≫ (F.m i).left = T₂.hom := Over.w ui
    have wj : uj.left ≫ (F.m j).left = T₂.hom := Over.w uj
    let nX : TX ⟶ p.obj (F.z i).obj := Over.homMk ui.left (by
      rw [← Over.w (F.m i), reassoc_of% wi]
      rfl)
    let nX' : TX ⟶ p.obj (F.z j).obj := Over.homMk uj.left (by
      rw [← Over.w (F.m j), reassoc_of% wj]
      rfl)
    obtain ⟨v₀, m, α, β, ⟨q₀, hq₀⟩, hα, hβ, -⟩ := F.rel i j TX hTX nX nX' (Over.OverMorphism.ext (wi.trans wj.symm)) y₂
    have hαl : (p.map α).left = m.left ≫ ui.left := congrArg (fun r ↦ r.left) hα
    have hβl : (p.map β).left = m.left ≫ uj.left := congrArg (fun r ↦ r.left) hβ
    have hme : Etale m.left := etale_over_left hTX v₀.etale m
    let v₁ : EtObj (Restrict.proj' B.hom p) := ⟨⟨v₀.obj, m.left ≫ T₂.hom, by
      rw [Category.assoc]
      exact Over.w m⟩, by
        change Etale (m.left ≫ T₂.hom)
        infer_instance⟩
    let m₁ : q.obj v₁.obj ⟶ T₂ := Over.homMk m.left rfl
    let α₁ : v₁.obj ⟶ (F.zr i).obj := Restrict.homMk (A := v₁.obj) (B := (F.zr i).obj) α (by
      change (p.map α).left ≫ (F.m i).left = m.left ≫ T₂.hom
      rw [hαl, Category.assoc, wi])
    let β₁ : v₁.obj ⟶ (F.zr j).obj := Restrict.homMk (A := v₁.obj) (B := (F.zr j).obj) β (by
      change (p.map β).left ≫ (F.m j).left = m.left ≫ T₂.hom
      rw [hβl, Category.assoc, wj])
    have hα₁ : q.map α₁ = m₁ ≫ ui := Over.OverMorphism.ext hαl
    have hβ₁ : q.map β₁ = m₁ ≫ uj := Over.OverMorphism.ext hβl
    refine ⟨v₁, m₁ ≫ π, α₁ ≫ a i, β₁ ≫ a j, ⟨q₀, ?_⟩, ?_, ?_, rfl⟩
    · change (m.left ≫ π₂ ≫ π₁) q₀ = y
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact (congrArg (fun r ↦ π₁ (π₂ r)) hq₀).trans ((congrArg π₁ hy₂').trans hy₁')
    · rw [Functor.map_comp, hα₁, Category.assoc, Category.assoc, hui]
    · rw [Functor.map_comp, hβ₁, Category.assoc, Category.assoc, huj]

end DescentFamily

section Main

variable {f : X ⟶ Y} [IsProper f] {s : Y ⟶ S} (H : IsEtaleStack p) (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) (He : IsEssSurjUnder (𝟙 X) p)
  (hfin : IsIndFiniteStack hp)

include H Hf Hg He hfin

/-- **XIII 1.4**, dimension `≤ 1`, the objects: if `f` is proper, the direct image functor is essentially surjective after every change of base. -/
theorem isEssSurjUnder_of_isProper : IsEssSurjUnder s (Pushforward.proj' f p) := by
  intro t _ y'
  -- charts of `t`, and their coproduct
  have hloc (y : (p.obj t.obj).left) : ∃ (N : (p.obj t.obj).left.Etale) (n : N.left) (z : EtObj p), N.hom n = y ∧ Nonempty (res hp t.obj N ⟶ z.obj) := by
    obtain ⟨t', ρ, hρ, ⟨q, hq⟩, z, hz, ⟨φ⟩⟩ := He (etaleOverBaseChange_id (p.obj t.obj)) y
    obtain ⟨N, n, κ, hn, -⟩ := exists_res_hom hp ρ hρ q
    exact ⟨N, n, ⟨z, hz⟩, hn.trans hq, ⟨κ ≫ φ⟩⟩
  choose N n z hn φ using hloc
  obtain ⟨x₀, a₀, -⟩ := exists_coproduct H z
  let c (y : (p.obj t.obj).left) : ObjChart hp (trivialDecoration p) x₀ t.obj := ⟨N y, z y, a₀ y, ⟨⟩, (φ y).some⟩
  obtain ⟨Z₃, z₃, Z₁, l, hl, F, hz₃, hZ₁, hF⟩ := exists_descentFamily hp t c (fun y ↦ ⟨y, n y, hn y⟩) (fun i j N₀ q q' ↦ by
    refine (Hg (z i).etale (z j).etale (resMap hp t.obj q ≫ (c i).φ) (resMap hp t.obj q' ≫ (c j).φ) (etaleOverBaseChange_id _)).mono ?_
    rintro t' ρ ⟨r, α, β, ω, hr, h₁, h₂⟩
    exact ⟨⟨r, hr⟩, α, β, ω, h₁, h₂, rfl⟩) y'
  -- the restriction of the stack
  let B := (Scheme.Etale.pullback f).obj Z₁
  let M := (Scheme.Etale.pullback t.proj).obj Z₃
  let f₁ : B.left ⟶ Z₁.left := pullback.fst Z₁.hom f
  have hsq : IsPullback B.hom f₁ f Z₁.hom := (IsPullback.of_hasPullback Z₁.hom f).flip
  have hBe : Etale B.hom := B.prop
  have hf₁ : IsProper f₁ := MorphismProperty.of_isPullback (P := @IsProper) hsq ‹_›
  let δ : M.left ⟶ B.left := SectionMap.directImageMap t.isPullback.w l hl
  have hδ : δ ≫ B.hom = M.hom ≫ (p.obj t.obj).hom := SectionMap.directImageMap_hom t.isPullback.w l hl
  have hδ' : δ ≫ f₁ = pullback.fst Z₃.hom t.proj ≫ l := SectionMap.directImageMap_fst t.isPullback.w l hl
  obtain ⟨x, a, hxs, hx⟩ := F.exists_isLocallyIso H
  let q := Restrict.proj' B.hom p
  let hq : q.IsFiberedInGroupoids := Restrict.isFiberedInGroupoids hp
  -- the object over the base change
  have hw : (resLeft hp t.obj M ≫ δ) ≫ B.hom = (p.obj (res hp t.obj M)).hom := by
    rw [Category.assoc, hδ, resLeft_hom]
  let s₁ : Restrict B.hom p := ⟨res hp t.obj M, resLeft hp t.obj M ≫ δ, hw⟩
  have ht₁ : IsPullback (resLeft hp t.obj M ≫ δ) (resLeft hp t.obj M ≫ pullback.fst Z₃.hom t.proj) f₁ l := by
    refine IsPullback.of_right (h₁₂ := B.hom) (h₂₂ := Z₁.hom) (v₁₃ := f) ?_ ?_ hsq
    · rw [hw, hl]
      exact (t.restrict hp Z₃).isPullback
    · rw [Category.assoc, Category.assoc, hδ']
  let t₁ : Pushforward f₁ q := ⟨Over.mk l, s₁, resLeft hp t.obj M ≫ pullback.fst Z₃.hom t.proj, ht₁⟩
  have hloc₁ : EtaleLocally q t₁.obj fun t' _ ↦ Nonempty (t' ⟶ x.obj) := by
    refine Restrict.etaleLocally hF ?_
    rintro t' ρ ⟨j, ψ, i, κ, hψ, -, -⟩
    exact ⟨(Restrict.homMk (A := s₁.overObj ρ) (B := (F.zr j).obj) ψ hψ : s₁.overObj ρ ⟶ (F.zr j).obj) ≫ a j⟩
  obtain ⟨D₁, δ₁, A₁, hδ₁, ⟨d, hd⟩, hA₁, ⟨β₁⟩⟩ := exists_hom_of_isLocallyIso (f := f₁) hq (Restrict.isEtaleStack H) (Restrict.isFaithfulUnder Hf)
    (Restrict.isFullUnder hp Hg) hfin.restrict hxs hx t₁ hloc₁ z₃
  -- back to the direct image on `Y`
  have hZ₃ : Etale Z₃.hom := Z₃.prop
  have hZ₁e : Etale Z₁.hom := Z₁.prop
  let D := Pushforward.unrestrict hsq D₁
  let A := Pushforward.unrestrict hsq A₁
  let g₁ : D₁.base ⟶ t₁.base := Pushforward.baseHom δ₁
  have hg₁ : g₁.left ≫ l = D₁.base.hom := Over.w g₁
  have hcomm : (p.map (Restrict.objHom (Pushforward.objHom δ₁))).left ≫ resLeft hp t.obj M ≫ pullback.fst Z₃.hom t.proj = D₁.proj ≫ g₁.left := Pushforward.comm δ₁
  let ρ : D ⟶ t := Pushforward.Hom.mk (A := D) (B := t)
    (Over.homMk (U := Over.mk (D₁.base.hom ≫ Z₁.hom)) (g₁.left ≫ Z₃.hom) (by
      change (g₁.left ≫ Z₃.hom) ≫ t.base.hom = D₁.base.hom ≫ Z₁.hom
      rw [Category.assoc, ← hl, reassoc_of% hg₁]))
    (Restrict.objHom (Pushforward.objHom δ₁) ≫ resHom hp t.obj M) (by
      have h₁ : (p.map (resHom hp t.obj M)).left ≫ t.proj = (resLeft hp t.obj M ≫ pullback.fst Z₃.hom t.proj) ≫ Z₃.hom := restrictHom_comm hp t Z₃
      rw [p.map_comp, Over.comp_left, Category.assoc, h₁]
      change _ = D₁.proj ≫ g₁.left ≫ Z₃.hom
      rw [← Category.assoc D₁.proj, ← hcomm]
      simp only [Category.assoc])
  refine ⟨D, ρ, ?_, ⟨d, ?_⟩, A, ?_, ⟨Pushforward.unrestrictMap hsq β₁⟩⟩
  · have h₁ : Etale g₁.left := hδ₁
    change Etale (g₁.left ≫ Z₃.hom)
    infer_instance
  · change (g₁.left ≫ Z₃.hom) d = y'
    rw [Scheme.Hom.comp_apply]
    exact (congrArg Z₃.hom hd).trans hz₃
  · have h₁ : Etale A₁.base.hom := hA₁
    change Etale (A₁.base.hom ≫ Z₁.hom)
    infer_instance

/-- **XIII 1.4**, dimension `≤ 1`: let `f : X ⟶ Y` be proper. Then `(𝓕, f)` is cohomologically proper in dimension `≤ 1`, relative to any `S`, for every ind-finite
stack `𝓕`. (A stack is given by its extension `𝓕` to all `X`-schemes, see `SGA.SGA1.ExposeXIII.BigStack`; the hypotheses `Hf`, `Hg`, `He` say that it comes from the
étale site of `X`. It is fibred in groupoids. Its sets of arrows are in the universe of the schemes. The base is any scheme.) -/
theorem isCohomologicallyProperStackLEOne_of_isProper : IsCohomologicallyProperStackLEOne s f p :=
  ⟨isFaithfulUnder_of_isProper hp H.toIsEtalePrestack (Hf.of_id _) (Hg.of_id _), isFullUnder_of_isProper hp H.toIsEtalePrestack (Hf.of_id _) (Hg.of_id _),
    isEssSurjUnder_of_isProper H Hf Hg He hfin⟩

end Main

end SGA.SGA1.ExposeXIII.BigStack
