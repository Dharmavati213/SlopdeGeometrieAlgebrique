/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVIII.UniversallySubmersiveDescent

/-!
# SGA 4 VIII 9.3: descent of subsheaves along a universally submersive morphism

Let `f : X' ⟶ X` be universally submersive, and `X'' = X' ×_X X'`. Let `A` be an étale sheaf of sets on `X`, with inverse
images `A'` on `X'` and `A''` on `X''`. A subsheaf of `A'` whose two inverse images in `A''` are equal is the inverse
image of exactly one subsheaf of `A` (`existsUnique_subsheaf`).

As in `UniversallySubmersiveDescent`, the sheaves `A'` and `A''` are given with the maps of sections, and it is part of
the data that they are inverse images.

The idea: let `x` be a section of `A` over `W`. The points of `W ×_X X'` near which `x` lies in the subsheaf form an open
set. This set is a union of fibres over `W`, so it comes from an open set of `W`.
-/

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeVIII

open SGA.SGA1.ExposeIX (UniversallySubmersive Submersive)

variable {X X' : Scheme.{u}}

/-- Two étale `T`-schemes over `W` with points over the same point of `W` have a common refinement through a point. -/
theorem exists_common_refinement {T : Scheme.{u}} {W V Z : T.Etale} (i : Z ⟶ W) (a : V ⟶ W) (z : Z.left) (v : V.left)
    (h : a.left v = i.left z) : ∃ (Z' : T.Etale) (b : Z' ⟶ Z) (l : Z' ⟶ V), z ∈ Set.range b.left ∧ l ≫ a = b ≫ i := by
  have hi : i.left ≫ W.hom = Z.hom := MorphismProperty.Over.w i
  obtain ⟨Z', b, z', l, hl, hz', hb⟩ := exists_etale_lift (m := 𝟙 T) i.left (hi.trans (Category.comp_id _).symm) a z v h
  exact ⟨Z', b, MorphismProperty.Over.homMk l (hl.trans (Category.comp_id _)), ⟨z', hz'⟩,
    MorphismProperty.Over.Hom.ext hb⟩

/-- A subpresheaf `G` of a presheaf `A` on the étale site is a subsheaf, if `A` is a sheaf: a section that lies in `G` near
every point lies in `G`. -/
def IsSubsheaf {T : Scheme.{u}} {A : T.Etaleᵒᵖ ⥤ Type w} (G : Subfunctor A) : Prop :=
  ∀ (W : T.Etale) (x : A.obj (op W)), (∀ v : W.left, ∃ (W' : T.Etale) (b : W' ⟶ W), v ∈ Set.range b.left ∧
    A.map b.op x ∈ G.obj (op W')) → x ∈ G.obj (op W)

/-- The inverse image of a subsheaf: the sections that are near every point the image of a section of the subsheaf. -/
def inverseImageSubsheaf {T T' : Scheme.{u}} {m : T' ⟶ T} {A : T.Etaleᵒᵖ ⥤ Type w} {A' : T'.Etaleᵒᵖ ⥤ Type w}
    (Φ : SectionMap m A A') (G : Subfunctor A) : Subfunctor A' where
  obj V := {x' | ∀ v : V.unop.left, ∃ (V' : T'.Etale) (a : V' ⟶ V.unop) (W : T.Etale) (k : V'.left ⟶ W.left)
    (hk : k ≫ W.hom = V'.hom ≫ m) (x : A.obj (op W)), v ∈ Set.range a.left ∧ x ∈ G.obj (op W) ∧
      A'.map a.op x' = Φ.app k hk x}
  map {V₁ V₂} i x' hx' v := by
    let i' : V₂.unop ⟶ V₁.unop := i.unop
    obtain ⟨V', a, W, k, hk, x, ⟨v', hv'⟩, hxG, hx⟩ := hx' (i'.left v)
    obtain ⟨Z, b, l, ⟨z, hz⟩, hl⟩ := exists_common_refinement i' a v v' hv'
    have hl' : (l.left ≫ k) ≫ W.hom = Z.hom ≫ m := by
      have h1 : l.left ≫ V'.hom = Z.hom := MorphismProperty.Over.w l
      rw [Category.assoc, hk, reassoc_of% h1]
    refine ⟨Z, b, W, l.left ≫ k, hl', x, ⟨z, hz⟩, hxG, ?_⟩
    have h1 : A'.map b.op (A'.map i x') = A'.map l.op (A'.map a.op x') := by
      have h2 := congrArg (fun r : Z ⟶ V₁.unop => A'.map r.op x') hl
      rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply] at h2
      exact h2.symm
    rw [h1, hx, Φ.map_app k hk l (l.left ≫ k) hl' rfl x]

/-- The image of a section of a subsheaf lies in the inverse image. -/
theorem app_mem_inverseImageSubsheaf {T T' : Scheme.{u}} {m : T' ⟶ T} {A : T.Etaleᵒᵖ ⥤ Type w}
    {A' : T'.Etaleᵒᵖ ⥤ Type w} (Φ : SectionMap m A A') (G : Subfunctor A) {W : T.Etale} {V : T'.Etale}
    (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) {x : A.obj (op W)} (hx : x ∈ G.obj (op W)) :
    Φ.app k hk x ∈ (inverseImageSubsheaf Φ G).obj (op V) := fun v =>
  ⟨V, 𝟙 V, W, k, hk, x, ⟨v, rfl⟩, hx, by rw [op_id, Functor.map_id_apply]⟩

variable {f : X' ⟶ X} {A : X.Etaleᵒᵖ ⥤ Type w} {A' : X'.Etaleᵒᵖ ⥤ Type w} {A'' : (pullback f f).Etaleᵒᵖ ⥤ Type w}
  (D : InverseImageData f A A' A'')

/-- Let `x` be a section of `A`, and `y'` a section of `A'`. If the images of `x` and of `y'` along the second projection are equal,
then `x` and `y'` agree near the corresponding point of `X'`. -/
theorem InverseImageData.exists_eq_near {W : X.Etale} (x : A.obj (op W)) {V : X'.Etale} (y' : A'.obj (op V))
    (κ : V.left ⟶ W.left) (hκ : κ ≫ W.hom = V.hom ≫ f) {Z : (pullback f f).Etale} (m : Z.left ⟶ V.left)
    (hm : m ≫ V.hom = Z.hom ≫ pullback.snd f f) (hmκ : (m ≫ κ) ≫ W.hom = Z.hom ≫ pullback.fst f f ≫ f)
    (h : D.Θ₂.app m hm y' = D.Ψ.app (m ≫ κ) hmκ x) (z : Z.left) :
    ∃ (V₅ : X'.Etale) (b : V₅ ⟶ V) (hb : (b.left ≫ κ) ≫ W.hom = V₅.hom ≫ f), m z ∈ Set.range b.left ∧
      A'.map b.op y' = D.Φ.app (b.left ≫ κ) hb x := by
  obtain ⟨V₂, d₂, W₂, k₂, hk₂, y, ⟨v₂, hv₂⟩, hy⟩ := D.isInverseImage.exists_local V y' (m z)
  obtain ⟨Z₄, b₄, z₄, m₂, hm₂, hz₄, hb₄⟩ := exists_etale_lift (m := pullback.snd f f) m hm d₂ z v₂ hv₂
  have hb₄h : b₄.left ≫ Z.hom = Z₄.hom := MorphismProperty.Over.w b₄
  have hd₂h : d₂.left ≫ V.hom = V₂.hom := MorphismProperty.Over.w d₂
  -- on `Z₄` the sections `x` and `y` of `A` agree
  let n : Z₄.left ⟶ W.left := b₄.left ≫ m ≫ κ
  have hn : n ≫ W.hom = Z₄.hom ≫ pullback.fst f f ≫ f := by
    have h1 : n ≫ W.hom = b₄.left ≫ (m ≫ κ) ≫ W.hom := by simp only [n, Category.assoc]
    rw [h1, hmκ, reassoc_of% hb₄h]
  have hκ₂ : (m₂ ≫ k₂) ≫ W₂.hom = Z₄.hom ≫ pullback.fst f f ≫ f := by
    rw [Category.assoc, hk₂, reassoc_of% hm₂, pullback.condition]
  have hl : (b₄.left ≫ m) ≫ V.hom = Z₄.hom ≫ pullback.snd f f := by
    rw [Category.assoc, hm, reassoc_of% hb₄h]
  have e1 : D.Ψ.app n hn x = D.Ψ.app (m₂ ≫ k₂) hκ₂ y := by
    have o1 := D.Ψ.map_app (m ≫ κ) hmκ b₄ n hn rfl x
    have o2 := D.Θ₂.map_app m hm b₄ (b₄.left ≫ m) hl rfl y'
    have o3 := D.Θ₂.app_map m₂ hm₂ d₂ (b₄.left ≫ m) hl hb₄ y'
    have o4 := D.comp₂ k₂ hk₂ m₂ hm₂ (m₂ ≫ k₂) hκ₂ rfl y
    rw [← o1, ← h, o2, ← o3, ← o4, ← hy]
  let W₃ : X.Etale := Etale.fibreProd W₂ W
  have hdκ : (d₂.left ≫ κ) ≫ W.hom = V₂.hom ≫ f := by rw [Category.assoc, hκ, reassoc_of% hd₂h]
  let κ₂ : V₂.left ⟶ W₃.left := pullback.lift k₂ (d₂.left ≫ κ) (hk₂.trans hdκ.symm)
  have hκf : κ₂ ≫ (Etale.fibreFst W₂ W).left = k₂ := pullback.lift_fst _ _ _
  have hκs : κ₂ ≫ (Etale.fibreSnd W₂ W).left = d₂.left ≫ κ := pullback.lift_snd _ _ _
  have hκh : κ₂ ≫ W₃.hom = V₂.hom ≫ f := by
    rw [← MorphismProperty.Over.w (Etale.fibreFst W₂ W)]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun r => r ≫ W₂.hom) hκf).trans hk₂)
  have hκ₃ : (m₂ ≫ κ₂) ≫ W₃.hom = Z₄.hom ≫ pullback.fst f f ≫ f := by
    rw [Category.assoc, hκh, reassoc_of% hm₂, pullback.condition]
  have e2 : D.Ψ.app (m₂ ≫ κ₂) hκ₃ (A.map (Etale.fibreFst W₂ W).op y) =
      D.Ψ.app (m₂ ≫ κ₂) hκ₃ (A.map (Etale.fibreSnd W₂ W).op x) := by
    rw [D.Ψ.app_map (m₂ ≫ κ₂) hκ₃ (Etale.fibreFst W₂ W) (m₂ ≫ k₂) hκ₂ (by rw [Category.assoc, hκf]) y,
      D.Ψ.app_map (m₂ ≫ κ₂) hκ₃ (Etale.fibreSnd W₂ W) n hn (by
        rw [Category.assoc, hκs, reassoc_of% hb₄]) x, e1]
  obtain ⟨W₄, c, w₄, hw₄, hc⟩ := D.isInverseImage'.eq_local W₃ _ _ Z₄ (m₂ ≫ κ₂) hκ₃ e2 z₄
  -- go back to a neighbourhood of the point of `V`
  obtain ⟨V₅, b₅, v₅, l₅, hl₅, hv₅, hb₅⟩ := exists_etale_lift κ₂ hκh c (m₂ z₄) w₄ (by
    rw [hw₄, Scheme.Hom.comp_apply])
  have h5 : b₅.left ≫ V₂.hom = V₅.hom := MorphismProperty.Over.w b₅
  have hk₅ : (b₅.left ≫ k₂) ≫ W₂.hom = V₅.hom ≫ f := by rw [Category.assoc, hk₂, reassoc_of% h5]
  have hk₅' : ((b₅ ≫ d₂).left ≫ κ) ≫ W.hom = V₅.hom ≫ f := by
    have h6 : (b₅ ≫ d₂).left ≫ V.hom = V₅.hom := MorphismProperty.Over.w (b₅ ≫ d₂)
    rw [Category.assoc, hκ, reassoc_of% h6]
  have hκ₅ : (l₅ ≫ c.left) ≫ W₃.hom = V₅.hom ≫ f := by rw [hb₅, Category.assoc, hκh, reassoc_of% h5]
  refine ⟨V₅, b₅ ≫ d₂, hk₅', ⟨v₅, ?_⟩, ?_⟩
  · have h1 : (b₅ ≫ d₂).left v₅ = d₂.left (b₅.left v₅) := Scheme.Hom.comp_apply b₅.left d₂.left v₅
    rw [h1, hv₅, ← Scheme.Hom.comp_apply, hb₄, Scheme.Hom.comp_apply, hz₄]
  · have p1 : A'.map (b₅ ≫ d₂).op y' = A'.map b₅.op (A'.map d₂.op y') := by
      rw [op_comp, Functor.map_comp_apply]
    have p2 : A'.map b₅.op (D.Φ.app k₂ hk₂ y) = D.Φ.app (b₅.left ≫ k₂) hk₅ y := D.Φ.map_app k₂ hk₂ b₅ _ hk₅ rfl y
    have p3 := D.Φ.app_map (l₅ ≫ c.left) hκ₅ (Etale.fibreFst W₂ W) (b₅.left ≫ k₂) hk₅ (by
      rw [hb₅, Category.assoc, hκf]) y
    have p4 := D.Φ.app_map (l₅ ≫ c.left) hκ₅ (Etale.fibreSnd W₂ W) ((b₅ ≫ d₂).left ≫ κ) hk₅' (by
      rw [hb₅, Category.assoc, hκs]
      exact (Category.assoc _ _ _).symm) x
    have p5 := D.Φ.app_map l₅ hl₅ c (l₅ ≫ c.left) hκ₅ rfl (A.map (Etale.fibreFst W₂ W).op y)
    have p6 := D.Φ.app_map l₅ hl₅ c (l₅ ≫ c.left) hκ₅ rfl (A.map (Etale.fibreSnd W₂ W).op x)
    rw [p1, hy, p2, ← p3, ← p5, hc, p6, p4]

variable {D}

/-- The points of `W ×_X X'` near which the section `x` of `A` lies in a subsheaf of `A'`. -/
def memLocus (G' : Subfunctor A') {W : X.Etale} (x : A.obj (op W)) : Set ((Etale.pullback f).obj W).left :=
  {w' | ∃ (Z : X'.Etale) (a : Z ⟶ (Etale.pullback f).obj W), w' ∈ Set.range a.left ∧
    D.Φ.app (a.left ≫ pullback.fst W.hom f) (comp_fst_hom a) x ∈ G'.obj (op Z)}

theorem isOpen_memLocus (G' : Subfunctor A') {W : X.Etale} (x : A.obj (op W)) :
    IsOpen (memLocus (D := D) G' x) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro w' ⟨Z, a, hw', h⟩
  exact ⟨Set.range a.left, fun w hw => ⟨Z, a, hw, h⟩, a.left.isOpenMap.isOpen_range, hw'⟩

/-- If the two inverse images of the subsheaf in `A''` are equal, then the set `memLocus` is a union of fibres over `W`. -/
theorem memLocus_saturated {G' : Subfunctor A'}
    (hG : inverseImageSubsheaf D.Θ₁ G' = inverseImageSubsheaf D.Θ₂ G') {W : X.Etale} (x : A.obj (op W))
    (w₁ w₂ : ((Etale.pullback f).obj W).left) (h12 : pullback.fst W.hom f w₁ = pullback.fst W.hom f w₂)
    (h : w₁ ∈ memLocus (D := D) G' x) : w₂ ∈ memLocus (D := D) G' x := by
  obtain ⟨Z₁, d₁, ⟨z₁, hz₁⟩, hd₁⟩ := h
  obtain ⟨z, hzf, hzs⟩ := exists_pair f W w₁ w₂ h12
  obtain ⟨Z₃, b₃, z₃, m₁, hm₁, hz₃, hb₃⟩ := exists_etale_lift (m := pullback.fst f f) (pairFst f W) (pairFst_hom f W) d₁ z z₁
    (hz₁.trans hzf.symm)
  have hb₃h : b₃.left ≫ ((Etale.pullback (pullback.fst f f ≫ f)).obj W).hom = Z₃.hom := MorphismProperty.Over.w b₃
  -- the image of `x` on `Z₃` lies in both inverse images
  let n : Z₃.left ⟶ W.left := b₃.left ≫ pullback.fst W.hom (pullback.fst f f ≫ f)
  have hn : n ≫ W.hom = Z₃.hom ≫ pullback.fst f f ≫ f := by
    have h1 : pullback.fst W.hom (pullback.fst f f ≫ f) ≫ W.hom =
      ((Etale.pullback (pullback.fst f f ≫ f)).obj W).hom ≫ pullback.fst f f ≫ f := pullback.condition
    simp only [n, Category.assoc]
    rw [h1, reassoc_of% hb₃h]
  have hn₁ : m₁ ≫ d₁.left ≫ pullback.fst W.hom f = n := by rw [reassoc_of% hb₃, pairFst_fst]
  have hmem : D.Ψ.app n hn x ∈ (inverseImageSubsheaf D.Θ₂ G').obj (op Z₃) := by
    rw [← hG, ← D.comp₁ (d₁.left ≫ pullback.fst W.hom f) (comp_fst_hom d₁) m₁ hm₁ n hn hn₁ x]
    exact app_mem_inverseImageSubsheaf D.Θ₁ G' m₁ hm₁ hd₁
  obtain ⟨Z₄, b₄, V, m, hm, y', ⟨z₄, hz₄⟩, hy', hb₄⟩ := hmem z₃
  have hb₄h : b₄.left ≫ Z₃.hom = Z₄.hom := MorphismProperty.Over.w b₄
  -- the étale scheme `V₁ = V ×_{X'} (W ×_X X')`
  let W' := (Etale.pullback f).obj W
  let V₁ : X'.Etale := Etale.fibreProd V W'
  let p : V₁ ⟶ V := Etale.fibreFst V W'
  let q : V₁ ⟶ W' := Etale.fibreSnd V W'
  let r : Z₄.left ⟶ W'.left := b₄.left ≫ b₃.left ≫ pairSnd f W
  have hr : r ≫ W'.hom = Z₄.hom ≫ pullback.snd f f := by
    simp only [r, W', Category.assoc]
    rw [pairSnd_hom, reassoc_of% hb₃h, reassoc_of% hb₄h]
  let t : Z₄.left ⟶ V₁.left := pullback.lift m r (hm.trans hr.symm)
  have htp : t ≫ p.left = m := pullback.lift_fst _ _ _
  have htq : t ≫ q.left = r := pullback.lift_snd _ _ _
  have ht : t ≫ V₁.hom = Z₄.hom ≫ pullback.snd f f := by
    rw [← MorphismProperty.Over.w p]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun s => s ≫ V.hom) htp).trans hm)
  let κ : V₁.left ⟶ W.left := q.left ≫ pullback.fst W.hom f
  have htκ : t ≫ κ = b₄.left ≫ n := by
    simp only [κ, n]
    rw [reassoc_of% htq]
    simp only [r, Category.assoc]
    rw [pairSnd_fst]
  have htκ' : (t ≫ κ) ≫ W.hom = Z₄.hom ≫ pullback.fst f f ≫ f := by
    rw [htκ, Category.assoc, hn, reassoc_of% hb₄h]
  have key : D.Θ₂.app t ht (A'.map p.op y') = D.Ψ.app (t ≫ κ) htκ' x := by
    rw [D.Θ₂.app_map t ht p m hm htp y', ← hb₄, D.Ψ.map_app n hn b₄ (t ≫ κ) htκ' htκ.symm x]
  obtain ⟨V₅, b, hb, ⟨v₅, hv₅⟩, hby⟩ := D.exists_eq_near x (A'.map p.op y') κ (comp_fst_hom q) t ht htκ' key z₄
  refine ⟨V₅, b ≫ q, ⟨v₅, ?_⟩, ?_⟩
  · have h1 : (b ≫ q).left v₅ = q.left (b.left v₅) := Scheme.Hom.comp_apply b.left q.left v₅
    rw [h1, hv₅, ← Scheme.Hom.comp_apply, htq]
    simp only [r]
    rw [Scheme.Hom.comp_apply, hz₄, Scheme.Hom.comp_apply, hz₃, hzs]
  · have h1 : D.Φ.app ((b ≫ q).left ≫ pullback.fst W.hom f) (comp_fst_hom (b ≫ q)) x = D.Φ.app (b.left ≫ κ) hb x :=
      app_congr D.Φ (Category.assoc _ _ _) _ _ x
    rw [h1, ← hby]
    exact G'.map b.op (G'.map p.op hy')

variable [UniversallySubmersive f]

/-- VIII.9.3: let `f : X' ⟶ X` be universally submersive, and let `A'` and `A''` be the inverse images of the sheaf `A` on
`X'` and on `X'' = X' ×_X X'`. A subsheaf `G'` of `A'` whose two inverse images in `A''` are equal is the inverse image of
exactly one subsheaf `G` of `A`. The sheaves `A'` and `A''` are given, with maps of sections that make them inverse images of `A`. -/
theorem existsUnique_subsheaf (D : InverseImageData f A A' A'') (G' : Subfunctor A') (hG' : IsSubsheaf G')
    (hG : inverseImageSubsheaf D.Θ₁ G' = inverseImageSubsheaf D.Θ₂ G') :
    ∃! G : Subfunctor A, IsSubsheaf G ∧ inverseImageSubsheaf D.Φ G = G' := by
  have hsurj : Surjective f := inferInstance
  -- a section of `A` near a point where its image lies in `G'`
  let G : Subfunctor A :=
    { obj := fun W => {x | ∀ w' : ((Etale.pullback f).obj W.unop).left, w' ∈ memLocus (D := D) G' x}
      map := by
        intro W₁ W₂ i x hx w'
        let i' : W₂.unop ⟶ W₁.unop := i.unop
        let j := (Etale.pullback f).map i'
        have hj : j.left ≫ pullback.fst W₁.unop.hom f = pullback.fst W₂.unop.hom f ≫ i'.left :=
          Etale.pullback_map_left_fst f i'
        obtain ⟨Z, a, ⟨z, hz⟩, ha⟩ := hx (j.left w')
        obtain ⟨Z', b, l, ⟨z', hz'⟩, hl⟩ := exists_common_refinement j a w' z hz
        refine ⟨Z', b, ⟨z', hz'⟩, ?_⟩
        have hll : l.left ≫ a.left = b.left ≫ j.left := congrArg (fun r : Z' ⟶ _ => r.left) hl
        have e1 : (l.left ≫ a.left ≫ pullback.fst W₁.unop.hom f) ≫ W₁.unop.hom = Z'.hom ≫ f := by
          have h1 := comp_fst_hom (l ≫ a)
          have h2 : (l ≫ a).left ≫ pullback.fst W₁.unop.hom f = l.left ≫ a.left ≫ pullback.fst W₁.unop.hom f :=
            Category.assoc _ _ _
          rwa [h2] at h1
        have e2 : l.left ≫ a.left ≫ pullback.fst W₁.unop.hom f =
            (b.left ≫ pullback.fst W₂.unop.hom f) ≫ i'.left := by
          rw [reassoc_of% hll, hj, Category.assoc]
        have e3 := D.Φ.map_app (a.left ≫ pullback.fst W₁.unop.hom f) (comp_fst_hom a) l
          (l.left ≫ a.left ≫ pullback.fst W₁.unop.hom f) e1 rfl x
        have e4 := D.Φ.app_map (b.left ≫ pullback.fst W₂.unop.hom f) (comp_fst_hom b) i'
          (l.left ≫ a.left ≫ pullback.fst W₁.unop.hom f) e1 e2.symm x
        have e5 := G'.map l.op ha
        rw [Set.mem_preimage, e3, ← e4] at e5
        exact e5 }
  -- `x` lies in `G` if and only if its image on `W ×_X X'` lies in `G'`
  have hmem : ∀ {W : X.Etale} {x : A.obj (op W)}, x ∈ G.obj (op W) → ∀ {V : X'.Etale} (k : V.left ⟶ W.left)
      (hk : k ≫ W.hom = V.hom ≫ f), D.Φ.app k hk x ∈ G'.obj (op V) := by
    intro W x hx V k hk
    refine hG' V _ fun v => ?_
    let i : V ⟶ (Etale.pullback f).obj W := Etale.toPullback k hk
    have hi : i.left ≫ pullback.fst W.hom f = k := Etale.toPullback_left_fst k hk
    obtain ⟨Z, a, ⟨z, hz⟩, ha⟩ := hx (i.left v)
    obtain ⟨Z', b, l, hb, hl⟩ := exists_common_refinement i a v z hz
    refine ⟨Z', b, hb, ?_⟩
    have hll : l.left ≫ a.left = b.left ≫ i.left := congrArg (fun r : Z' ⟶ _ => r.left) hl
    have e1 : (b.left ≫ k) ≫ W.hom = Z'.hom ≫ f := by
      have h1 : b.left ≫ V.hom = Z'.hom := MorphismProperty.Over.w b
      rw [Category.assoc, hk, reassoc_of% h1]
    have e2 : l.left ≫ a.left ≫ pullback.fst W.hom f = b.left ≫ k := by rw [reassoc_of% hll, hi]
    have e3 := D.Φ.map_app (a.left ≫ pullback.fst W.hom f) (comp_fst_hom a) l (b.left ≫ k) e1 e2 x
    have e4 := D.Φ.map_app k hk b (b.left ≫ k) e1 rfl x
    have e5 := G'.map l.op ha
    rw [Set.mem_preimage, e3, ← e4] at e5
    exact e5
  refine ⟨G, ⟨fun W x hx w' => ?_, le_antisymm (fun V x' hx' => ?_) (fun V x' hx' v => ?_)⟩, ?_⟩
  · -- `G` is a subsheaf
    obtain ⟨W', b, ⟨w, hw⟩, hb⟩ := hx (pullback.fst W.hom f w')
    obtain ⟨Z, a, ⟨z, hz⟩, l, hl⟩ : ∃ (Z : X'.Etale) (a : Z ⟶ (Etale.pullback f).obj W), w' ∈ Set.range a.left ∧
        ∃ l : Z.left ⟶ W'.left, l ≫ b.left = a.left ≫ pullback.fst W.hom f := by
      obtain ⟨Z, a, z, l, hl, hz, hb'⟩ := exists_etale_lift (pullback.fst W.hom f) (fst_hom W) b w' w hw
      exact ⟨Z, a, ⟨z, hz⟩, l, hb'⟩
    have hlh : l ≫ W'.hom = Z.hom ≫ f := by
      rw [← MorphismProperty.Over.w b]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (fun r => r ≫ W.hom) hl).trans (comp_fst_hom a))
    refine ⟨Z, a, ⟨z, hz⟩, ?_⟩
    rw [← D.Φ.app_map l hlh b _ (comp_fst_hom a) hl x]
    exact hmem hb l hlh
  · -- the inverse image of `G` is contained in `G'`
    refine hG' _ _ fun v => ?_
    obtain ⟨V', a, W, k, hk, x, hv, hxG, hx⟩ := hx' v
    refine ⟨V', a, hv, ?_⟩
    have h1 : A'.map a.op x' ∈ G'.obj (op V') := by
      rw [hx]
      exact hmem hxG k hk
    exact h1
  · -- the subsheaf `G'` is contained in the inverse image of `G`
    obtain ⟨V₁, a, W, k, hk, x, ⟨v₁, hv₁⟩, hx⟩ := D.isInverseImage.exists_local V.unop x' v
    obtain ⟨O, hO⟩ := exists_opens_of_saturated f W (memLocus (D := D) G' x) (isOpen_memLocus G' x)
      (fun w₁ w₂ => memLocus_saturated hG x w₁ w₂)
    -- `V₁` goes to the open part `O` of `W`
    have hk' : Set.range k ⊆ (O : Set W.left) := by
      rintro _ ⟨v', rfl⟩
      let i : V₁ ⟶ (Etale.pullback f).obj W := Etale.toPullback k hk
      have hi : i.left ≫ pullback.fst W.hom f = k := Etale.toPullback_left_fst k hk
      have h1 : pullback.fst W.hom f (i.left v') ∈ O := by
        rw [hO]
        refine ⟨V₁, i, ⟨v', rfl⟩, ?_⟩
        rw [app_congr D.Φ hi _ hk x, ← hx]
        exact G'.map a.op hx'
      have h2 : k v' = pullback.fst W.hom f (i.left v') :=
        (congr($hi v')).symm.trans (Scheme.Hom.comp_apply i.left (pullback.fst W.hom f) v')
      exact h2 ▸ h1
    let W₁ : X.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ W.hom) (by
      have : Etale W.hom := W.prop
      exact inferInstanceAs (Etale (O.ι ≫ W.hom)))
    let b : W₁ ⟶ W := MorphismProperty.Over.homMk O.ι rfl
    let k₁ : V₁.left ⟶ W₁.left := IsOpenImmersion.lift O.ι k (hk'.trans_eq (Scheme.Opens.range_ι O).symm)
    have hk₁b : k₁ ≫ b.left = k := IsOpenImmersion.lift_fac _ _ _
    have hk₁ : k₁ ≫ W₁.hom = V₁.hom ≫ f := by
      have h1 : k₁ ≫ W₁.hom = (k₁ ≫ b.left) ≫ W.hom := (Category.assoc _ _ _).symm
      rw [h1, hk₁b, hk]
    refine ⟨V₁, a, W₁, k₁, hk₁, A.map b.op x, ⟨v₁, hv₁⟩, fun w' => ?_, ?_⟩
    · -- on `O`, the section `x` lies in `G`
      let j := (Etale.pullback f).map b
      have hj : j.left ≫ pullback.fst W.hom f = pullback.fst W₁.hom f ≫ b.left := Etale.pullback_map_left_fst f b
      have h1 : j.left w' ∈ memLocus (D := D) G' x := by
        refine (hO _).1 ?_
        have h2 : pullback.fst W.hom f (j.left w') = b.left (pullback.fst W₁.hom f w') :=
          (Scheme.Hom.comp_apply j.left (pullback.fst W.hom f) w').symm.trans
            ((congr($hj w')).trans (Scheme.Hom.comp_apply (pullback.fst W₁.hom f) b.left w'))
        have h3 : b.left (pullback.fst W₁.hom f w') ∈ O := (pullback.fst W₁.hom f w').2
        exact h2 ▸ h3
      obtain ⟨Z, c, ⟨z, hz⟩, hc⟩ := h1
      obtain ⟨Z', e, l, he, hl⟩ := exists_common_refinement j c w' z hz
      refine ⟨Z', e, he, ?_⟩
      have hll : l.left ≫ c.left = e.left ≫ j.left := congrArg (fun r : Z' ⟶ _ => r.left) hl
      have e1 : (l.left ≫ c.left ≫ pullback.fst W.hom f) ≫ W.hom = Z'.hom ≫ f := by
        have h1 := comp_fst_hom (l ≫ c)
        have h2 : (l ≫ c).left ≫ pullback.fst W.hom f = l.left ≫ c.left ≫ pullback.fst W.hom f := Category.assoc _ _ _
        rwa [h2] at h1
      have e2 : l.left ≫ c.left ≫ pullback.fst W.hom f = (e.left ≫ pullback.fst W₁.hom f) ≫ b.left := by
        rw [reassoc_of% hll, hj, Category.assoc]
      have e3 := D.Φ.map_app (c.left ≫ pullback.fst W.hom f) (comp_fst_hom c) l _ e1 rfl x
      have e4 := D.Φ.app_map (e.left ≫ pullback.fst W₁.hom f) (comp_fst_hom e) b _ e1 e2.symm x
      have e5 := G'.map l.op hc
      rw [Set.mem_preimage, e3, ← e4] at e5
      exact e5
    · exact hx.trans (D.Φ.app_map k₁ hk₁ b k hk hk₁b x).symm
  · -- uniqueness
    rintro H ⟨hH, hHG⟩
    refine le_antisymm (fun W x hx w' => ?_) (fun W x hx => ?_)
    · refine ⟨(Etale.pullback f).obj W.unop, 𝟙 _, ⟨w', rfl⟩, ?_⟩
      rw [← hHG]
      exact app_mem_inverseImageSubsheaf D.Φ H _ _ hx
    · refine hH _ _ fun w => ?_
      obtain ⟨w', hw'⟩ := (pullback.fst W.unop.hom f).surjective w
      have h1 : D.Φ.app (V := (Etale.pullback f).obj W.unop) (pullback.fst W.unop.hom f) (fst_hom W.unop) x ∈
          (inverseImageSubsheaf D.Φ H).obj (op ((Etale.pullback f).obj W.unop)) := by
        rw [hHG]
        exact hmem hx _ _
      obtain ⟨V', a, W₂, k, hk, y, ⟨v', hv'⟩, hy, hxy⟩ := h1 w'
      -- near `w` the sections `x` and `y` agree
      let W₃ : X.Etale := Etale.fibreProd W₂ W.unop
      let κ : V'.left ⟶ W₃.left := pullback.lift k (a.left ≫ pullback.fst W.unop.hom f) (hk.trans (comp_fst_hom a).symm)
      have hκf : κ ≫ (Etale.fibreFst W₂ W.unop).left = k := pullback.lift_fst _ _ _
      have hκs : κ ≫ (Etale.fibreSnd W₂ W.unop).left = a.left ≫ pullback.fst W.unop.hom f := pullback.lift_snd _ _ _
      have hκ : κ ≫ W₃.hom = V'.hom ≫ f := by
        rw [← MorphismProperty.Over.w (Etale.fibreFst W₂ W.unop)]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (fun r => r ≫ W₂.hom) hκf).trans hk)
      have e : D.Φ.app κ hκ (A.map (Etale.fibreFst W₂ W.unop).op y) = D.Φ.app κ hκ (A.map (Etale.fibreSnd W₂ W.unop).op x) := by
        rw [D.Φ.app_map κ hκ (Etale.fibreFst W₂ W.unop) k hk hκf y,
          D.Φ.app_map κ hκ (Etale.fibreSnd W₂ W.unop) _ (comp_fst_hom a) hκs x, ← hxy]
        exact D.Φ.map_app _ (fst_hom W.unop) a _ (comp_fst_hom a) rfl x
      obtain ⟨W₄, c, w₄, hw₄, hc⟩ := D.isInverseImage.eq_local W₃ _ _ V' κ hκ e v'
      refine ⟨W₄, c ≫ Etale.fibreSnd W₂ W.unop, ⟨w₄, ?_⟩, ?_⟩
      · have h2 : (c ≫ Etale.fibreSnd W₂ W.unop).left w₄ = (Etale.fibreSnd W₂ W.unop).left (c.left w₄) :=
          Scheme.Hom.comp_apply _ _ _
        have h3 : (Etale.fibreSnd W₂ W.unop).left (κ v') = pullback.fst W.unop.hom f (a.left v') :=
          (Scheme.Hom.comp_apply κ (Etale.fibreSnd W₂ W.unop).left v').symm.trans
            ((congr($hκs v')).trans (Scheme.Hom.comp_apply a.left (pullback.fst W.unop.hom f) v'))
        have h4 : pullback.fst W.unop.hom f (a.left v') = w :=
          (congrArg (fun p => pullback.fst W.unop.hom f p) hv').trans hw'
        rw [h2, hw₄]
        exact h3.trans h4
      · have h2 : A.map (c ≫ Etale.fibreSnd W₂ W.unop).op x = A.map c.op (A.map (Etale.fibreFst W₂ W.unop).op y) := by
          rw [op_comp, Functor.map_comp_apply, ← hc]
        have h3 : A.map (c ≫ Etale.fibreSnd W₂ W.unop).op x ∈ H.obj (op W₄) := by
          rw [h2]
          exact H.map c.op (H.map (Etale.fibreFst W₂ W.unop).op hy)
        exact h3

end SGA.SGA4.ExposeVIII
