/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackClassSheaf

/-!
# SGA 1, Exposé XIII, 1.4: from the fibre to a neighbourhood

Let `f : X ⟶ Y` be proper, and `t` an object of a stack over a base change `X' = X ×_Y Y'`.

* `ObjChart`: a map from a part of `t` to a decorated object over an étale `X`-scheme.
* `exists_descentFamily`: suppose that `X'` is covered by charts which agree on the overlaps. Near a point of `Y'`, there are decorated objects over an étale
  covering of `X ×_Y Z₁`, where `Z₁` is étale over `Y`. They are locally isomorphic on the overlaps, and the charts factor locally through them.

The proof is proper base change for the sheaf of classes of decorated objects.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local existsUnique_section_of_cover)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

open ClassSheaf

variable {X Y : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} (hp : p.IsFiberedInGroupoids) {𝓓 : Decoration p} {x : EtObj p}

section Maps

/-- The map of the bases of an arrow, as a map of étale schemes. -/
def EtObj.mapU {z r : EtObj p} (i : r.obj ⟶ z.obj) : r.U ⟶ z.U := MorphismProperty.Over.homMk (p.map i).left (Over.w (p.map i))

lemma EtObj.overMap_mapU {z r : EtObj p} (i : r.obj ⟶ z.obj) : overMap (EtObj.mapU i) ≫ z.n = r.n ≫ p.map i :=
  Over.OverMorphism.ext ((Category.comp_id (p.map i).left).trans (Category.id_comp (p.map i).left).symm)

lemma resLeft_hom (t : 𝓕) (N : (p.obj t).left.Etale) : resLeft hp t N ≫ N.hom ≫ (p.obj t).hom = (p.obj (res hp t N)).hom := by
  rw [← Over.w (p.map (resHom hp t N)), map_resHom_left, Category.assoc]

variable {t : 𝓕} {N M : (p.obj t).left.Etale} {z z' : EtObj p}

/-- The map of bases of an arrow from a restriction of `t`. -/
def arrowMap (φ : res hp t N ⟶ z.obj) : N.left ⟶ z.U.left := inv (resLeft hp t N) ≫ (p.map φ).left

lemma resLeft_arrowMap (φ : res hp t N ⟶ z.obj) : resLeft hp t N ≫ arrowMap hp φ = (p.map φ).left := IsIso.hom_inv_id_assoc _ _

lemma arrowMap_hom (φ : res hp t N ⟶ z.obj) : arrowMap hp φ ≫ z.U.hom = N.hom ≫ (p.obj t).hom := by
  rw [← cancel_epi (resLeft hp t N), resLeft_hom, ← Category.assoc, resLeft_arrowMap]
  exact Over.w (p.map φ)

lemma arrowMap_resMap (a : M ⟶ N) (φ : res hp t N ⟶ z.obj) : arrowMap hp (resMap hp t a ≫ φ) = a.left ≫ arrowMap hp φ := by
  rw [← cancel_epi (resLeft hp t M), resLeft_arrowMap, p.map_comp, Over.comp_left, ← resLeft_arrowMap, ← Category.assoc, resMap_left, Category.assoc]

/-- The class of a decorated object with an arrow to `x`, over its base. -/
def zcls (a : z.obj ⟶ x.obj) (d : 𝓓.D z) : (sheaf hp 𝓓 x).obj.obj (op z.U) := scls hp ⟨z, a, d, z.n⟩

lemma map_zcls (a : z.obj ⟶ x.obj) (d : 𝓓.D z) (i : z'.obj ⟶ z.obj) :
    (sheaf hp 𝓓 x).obj.map (EtObj.mapU i).op (zcls hp a d) = zcls hp (i ≫ a) (𝓓.pull i d) := by
  refine (map_scls hp _ _).trans ((scls_eq_iff hp _ _).2 ?_)
  have h := (Decoration.Rel.pull hp (etale_overOf z'.U) d i z'.n).symm
  rw [← EtObj.overMap_mapU] at h
  exact h

variable {E' : Sheaf (p.obj t).left.smallEtaleTopology (Type u)} (Ψ : SectionMap (p.obj t).hom (sheaf hp 𝓓 x).obj E'.obj)

/-- An étale arrow to a restriction of `t`, as a map of étale schemes. -/
lemma exists_etale_of_arrow {t' : 𝓕} (ρ : t' ⟶ res hp t N) (hρ : Etale (p.map ρ).left) :
    ∃ (M : (p.obj t).left.Etale) (b : M ⟶ N) (e : M.left = (p.obj t').left), b.left = eqToHom e ≫ (p.map ρ).left ≫ resLeft hp t N :=
  have hN : Etale N.hom := N.prop
  ⟨Scheme.Etale.mk (((p.map ρ).left ≫ resLeft hp t N) ≫ N.hom), MorphismProperty.Over.homMk ((p.map ρ).left ≫ resLeft hp t N) rfl, rfl,
    (Category.id_comp _).symm⟩

/-- Decorated objects with the same germ give the same section. -/
lemma app_zcls_eq_of_germEq {a : z.obj ⟶ x.obj} {d : 𝓓.D z} {a' : z'.obj ⟶ x.obj} {d' : 𝓓.D z'} {φ : res hp t N ⟶ z.obj} {φ' : res hp t N ⟶ z'.obj}
    (h : 𝓓.GermEq (res hp t N) d φ d' φ') :
    Ψ.app (arrowMap hp φ) (arrowMap_hom hp φ) (zcls hp a d) = Ψ.app (arrowMap hp φ') (arrowMap_hom hp φ') (zcls hp a' d') := by
  refine section_eq_of_local E' fun y ↦ ?_
  obtain ⟨t', ρ, hρ, ⟨y', hy'⟩, r, i, j, ω, h₁, h₂, h₃⟩ := h ((inv (resLeft hp t N)) y)
  have hN : Etale N.hom := N.prop
  let M : (p.obj t).left.Etale := Scheme.Etale.mk (((p.map ρ).left ≫ resLeft hp t N) ≫ N.hom)
  let b : M ⟶ N := MorphismProperty.Over.homMk ((p.map ρ).left ≫ resLeft hp t N) rfl
  have hk : (p.map ω).left ≫ r.U.hom = M.hom ≫ (p.obj t).hom := by
    refine (Over.w (p.map ω)).trans ?_
    change _ = (((p.map ρ).left ≫ resLeft hp t N) ≫ N.hom) ≫ (p.obj t).hom
    rw [Category.assoc, Category.assoc, resLeft_hom, Over.w]
  have key {z₁ : EtObj p} (k : r.obj ⟶ z₁.obj) (φ₁ : res hp t N ⟶ z₁.obj) (hk₁ : ω ≫ k = ρ ≫ φ₁) :
      (p.map ω).left ≫ (EtObj.mapU k).left = b.left ≫ arrowMap hp φ₁ := by
    change (p.map ω).left ≫ (p.map k).left = ((p.map ρ).left ≫ resLeft hp t N) ≫ arrowMap hp φ₁
    rw [Category.assoc, resLeft_arrowMap, ← Over.comp_left, ← Over.comp_left, ← p.map_comp, ← p.map_comp, hk₁]
  refine ⟨M, b, y', ?_, ?_⟩
  · change ((p.map ρ).left ≫ resLeft hp t N) y' = y
    rw [Scheme.Hom.comp_apply, hy', resLeft_inv_apply]
  · rw [Ψ.map_app_eq _ _ b (EtObj.mapU i) (p.map ω).left hk (key i φ h₁), Ψ.map_app_eq _ _ b (EtObj.mapU j) (p.map ω).left hk (key j φ' h₂), map_zcls,
      map_zcls]
    refine congrArg (Ψ.app (W := r.U) (V := M) (p.map ω).left hk) ((scls_eq_iff hp _ _).2 ?_)
    change 𝓓.Rel _ (𝓓.pull i d) r.n (𝓓.pull j d') r.n
    rw [h₃]
    exact Decoration.Rel.refl hp (etale_overOf r.U) _ _

variable {Ψ}

/-- If two decorated objects give the same section, then an arrow to the first one gives, locally, an arrow to the second one with the same germ. -/
lemma etaleLocally_exists_germEq (HΨ : Ψ.IsInverseImage) {a : z.obj ⟶ x.obj} {d : 𝓓.D z} {a' : z'.obj ⟶ x.obj} {d' : 𝓓.D z'} (φ : res hp t N ⟶ z.obj)
    (k' : N.left ⟶ z'.U.left) (hk' : k' ≫ z'.U.hom = N.hom ≫ (p.obj t).hom)
    (h : Ψ.app (arrowMap hp φ) (arrowMap_hom hp φ) (zcls hp a d) = Ψ.app k' hk' (zcls hp a' d')) :
    EtaleLocally p (res hp t N) fun t' ρ ↦ ∃ ψ : t' ⟶ z'.obj, (p.map ψ).left = (p.map ρ).left ≫ resLeft hp t N ≫ k' ∧
      𝓓.GermEq t' d (ρ ≫ φ) d' ψ := by
  intro y₀
  let y : N.left := resLeft hp t N y₀
  let κ := Scheme.Etale.overProdLift _ (arrowMap_hom hp φ) k' hk'
  have hκ := Scheme.Etale.overProdLift_hom _ (arrowMap_hom hp φ) k' hk'
  have hκ₁ : κ ≫ (Scheme.Etale.fibreFst z.U z'.U).left = arrowMap hp φ := Scheme.Etale.overProdLift_fst _ (arrowMap_hom hp φ) k' hk'
  have hκ₂ : κ ≫ (Scheme.Etale.fibreSnd z.U z'.U).left = k' := Scheme.Etale.overProdLift_snd _ (arrowMap_hom hp φ) k' hk'
  have e₁ : Ψ.app κ hκ ((sheaf hp 𝓓 x).obj.map (Scheme.Etale.fibreFst z.U z'.U).op (zcls hp a d)) =
      Ψ.app κ hκ ((sheaf hp 𝓓 x).obj.map (Scheme.Etale.fibreSnd z.U z'.U).op (zcls hp a' d')) :=
    (Ψ.app_map κ hκ _ _ (arrowMap_hom hp φ) hκ₁ _).trans (h.trans (Ψ.app_map κ hκ _ _ hk' hκ₂ _).symm)
  obtain ⟨N₁, b, W₁, c, k₁, n₁, hk₁, hc, hn₁, e₂⟩ := HΨ.exists_map_eq e₁ y
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at e₂
  have e₃ := (scls_eq_iff hp _ _).1 ((map_scls hp (c ≫ Scheme.Etale.fibreFst z.U z'.U) ⟨z, a, d, z.n⟩).symm.trans
    (e₂.trans (map_scls hp (c ≫ Scheme.Etale.fibreSnd z.U z'.U) ⟨z', a', d', z'.n⟩)))
  obtain ⟨v, m, α, β, ⟨q, hq⟩, hα, hβ, hαβ⟩ := e₃ (k₁ n₁)
  -- a part of `t` which goes to `v`
  obtain ⟨N₂, b₂, k₂, n₂, hk₂, hkb, hn₂, -⟩ := Scheme.Etale.exists_lift_of_apply_eq k₁ hk₁ (v.toU m) n₁ q hq
  have hkm : k₂ ≫ m.left = b₂.left ≫ k₁ := hkb
  have hαl : (p.map α).left = m.left ≫ c.left ≫ (Scheme.Etale.fibreFst z.U z'.U).left := by
    rw [hα]
    exact congrArg (m.left ≫ ·) (Category.comp_id _)
  have hβl : (p.map β).left = m.left ≫ c.left ≫ (Scheme.Etale.fibreSnd z.U z'.U).left := by
    rw [hβ]
    exact congrArg (m.left ≫ ·) (Category.comp_id _)
  let g : p.obj (res hp t N₂) ⟶ p.obj v.obj := Over.homMk (resLeft hp t N₂ ≫ k₂) (by
    have h₁ : k₂ ≫ (p.obj v.obj).hom = N₂.hom ≫ (p.obj t).hom := hk₂
    rw [Category.assoc, h₁, resLeft_hom])
  have hgα : g ≫ p.map α = p.map (resMap hp t (b₂ ≫ b) ≫ φ) := by
    refine Over.OverMorphism.ext ?_
    change (resLeft hp t N₂ ≫ k₂) ≫ (p.map α).left = _
    rw [← resLeft_arrowMap, arrowMap_resMap, hαl, Category.assoc, reassoc_of% hkm, reassoc_of% hc, hκ₁]
    rfl
  obtain ⟨τ, ⟨hτ, hτ'⟩, -⟩ := hp.unique_lift α (resMap hp t (b₂ ≫ b) ≫ φ) g hgα
  refine ⟨res hp t N₂, resMap hp t (b₂ ≫ b), etale_resMap hp t _, ⟨(inv (resLeft hp t N₂)) n₂, ?_⟩, τ ≫ β, ?_, .of_eq α β τ hτ' rfl hαβ⟩
  · apply (resLeft hp t N).injective
    rw [← Scheme.Hom.comp_apply, resMap_left, Scheme.Hom.comp_apply, resLeft_inv_apply]
    change (b₂.left ≫ b.left) n₂ = y
    rw [Scheme.Hom.comp_apply, hn₂, hn₁]
  · rw [← Category.assoc, resMap_left, p.map_comp, Over.comp_left, hτ, hβl]
    change (resLeft hp t N₂ ≫ k₂) ≫ _ = (resLeft hp t N₂ ≫ b₂.left ≫ b.left) ≫ k'
    rw [Category.assoc, reassoc_of% hkm, reassoc_of% hc, hκ₂]
    simp only [Category.assoc]

end Maps

variable (𝓓 x) in
/-- A map from a part of `t` to a decorated object over an étale `X`-scheme, which has an arrow to `x`. -/
structure ObjChart (t : 𝓕) where
  /-- The part of the base of `t`. -/
  N : (p.obj t).left.Etale
  /-- The object. -/
  z : EtObj p
  a : z.obj ⟶ x.obj
  /-- The decoration. -/
  d : 𝓓.D z
  /-- The map. -/
  φ : res hp t N ⟶ z.obj

/-- Decorated objects over an étale covering of `B`, which are locally isomorphic on the overlaps. -/
structure DescentFamily (𝓓 : Decoration p) (B : X.Etale) where
  /-- The indices. -/
  J : Type u
  /-- The objects. -/
  z : J → EtObj p
  /-- The decorations. -/
  d (j : J) : 𝓓.D (z j)
  /-- The maps to `B`. -/
  m (j : J) : p.obj (z j).obj ⟶ overOf B
  covers (y : B.left) : ∃ j, y ∈ Set.range (m j).left
  rel (j j' : J) (T : Over X) (hT : Etale T.hom) (n : T ⟶ p.obj (z j).obj) (n' : T ⟶ p.obj (z j').obj) (h : n ≫ m j = n' ≫ m j') : 𝓓.Rel T (d j) n (d j') n'

section Main

variable {f : X ⟶ Y} [IsProper f] (t : Pushforward f p) {I : Type u} (c : I → ObjChart hp 𝓓 x t.obj)

/-- **XIII 1.4**, the main step: charts of `t` which agree on the overlaps come, near a point of the base, from decorated objects over an étale scheme over the
inverse image of an étale `Y`-scheme. -/
theorem exists_descentFamily (hcov : ∀ y : (p.obj t.obj).left, ∃ (i : I) (n : (c i).N.left), (c i).N.hom n = y)
    (hcompat : ∀ (i j : I) (N₀ : (p.obj t.obj).left.Etale) (q : N₀ ⟶ (c i).N) (q' : N₀ ⟶ (c j).N),
      𝓓.GermEq (res hp t.obj N₀) (c i).d (resMap hp t.obj q ≫ (c i).φ) (c j).d (resMap hp t.obj q' ≫ (c j).φ)) (y' : t.base.left) :
    ∃ (Z₃ : t.base.left.Etale) (z₃ : Z₃.left) (Z₁ : Y.Etale) (l : Z₃.left ⟶ Z₁.left) (hl : l ≫ Z₁.hom = Z₃.hom ≫ t.base.hom)
      (F : DescentFamily 𝓓 ((Scheme.Etale.pullback f).obj Z₁)), Z₃.hom z₃ = y' ∧ IsAffine Z₁.left ∧
      EtaleLocally p (t.restrict hp Z₃).obj fun t' ρ ↦ ∃ (j : F.J) (ψ : t' ⟶ (F.z j).obj) (i : I) (κ : t' ⟶ res hp t.obj (c i).N),
        (p.map ψ).left ≫ (F.m j).left = (p.map ρ).left ≫ resLeft hp t.obj ((Scheme.Etale.pullback t.proj).obj Z₃) ≫
          SectionMap.directImageMap t.isPullback.w l hl ∧
        κ ≫ resHom hp t.obj (c i).N = ρ ≫ resHom hp t.obj ((Scheme.Etale.pullback t.proj).obj Z₃) ∧
        𝓓.GermEq t' (c i).d (κ ≫ (c i).φ) (F.d j) ψ := by
  let E := sheaf hp 𝓓 x
  let E' := (Scheme.etalePullback (p.obj t.obj).hom).obj E
  let Ψ : SectionMap (p.obj t.obj).hom E.obj E'.obj := SectionMap.unitSheaf (p.obj t.obj).hom E
  have HΨ : Ψ.IsInverseImage := SectionMap.isInverseImage_unitSheaf _ E
  have hsq := t.isPullback
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app E) := Scheme.isIso_etaleBaseChangeMap_of_isProper hsq E
  -- the section given by the charts
  let T := Scheme.Etale.top t.base.left
  let O := (Scheme.Etale.pullback t.proj).obj T
  have htop (i : I) : ((c i).N.hom ≫ t.proj) ≫ T.hom = (c i).N.hom ≫ t.proj := Category.comp_id _
  let a (i : I) : (c i).N ⟶ O := Scheme.Etale.toPullback ((c i).N.hom ≫ t.proj) (htop i)
  let s (i : I) : E'.obj.obj (op (c i).N) := Ψ.app (arrowMap hp (c i).φ) (arrowMap_hom hp (c i).φ) (zcls hp (c i).a (c i).d)
  have hs {M : (p.obj t.obj).left.Etale} (i : I) (q : M ⟶ (c i).N) : E'.obj.map q.op (s i) =
      Ψ.app (arrowMap hp (resMap hp t.obj q ≫ (c i).φ)) (arrowMap_hom hp _) (zcls hp (c i).a (c i).d) :=
    Ψ.map_app _ _ q _ _ (arrowMap_resMap hp q (c i).φ).symm _
  obtain ⟨ε₀, hε₀, -⟩ := existsUnique_section_of_cover E' O (fun i ↦ (c i).N) a (fun y ↦ by
    obtain ⟨i, n, hn⟩ := hcov (pullback.snd T.hom t.proj y)
    refine ⟨i, n, ?_⟩
    have hO : IsIso O.hom := inferInstanceAs (IsIso (pullback.snd (𝟙 t.base.left) t.proj))
    apply O.hom.injective
    refine Eq.trans ?_ hn
    have h₁ : (a i).left ≫ O.hom = (c i).N.hom := MorphismProperty.Over.w (a i)
    rw [← h₁]
    rfl) s (fun i j M q q' _ ↦ by
    rw [hs, hs]
    exact app_zcls_eq_of_germEq hp Ψ (hcompat i j M q q'))
  obtain ⟨Z₄, b₄, Z₅, l₅, hl₅, ε₅, ⟨z₄, hz₄⟩, hε₅⟩ := (HΨ.pushSquare hsq.w).exists_local T ε₀ y'
  -- an affine part of the base
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (x := l₅ z₄) (U := ⊤) trivial
  have hWa : IsAffine (W : Scheme.{u}) := hW
  let Z₁ : Y.Etale := Scheme.Etale.mk (W.ι ≫ Z₅.hom)
  let β₁ : Z₁ ⟶ Z₅ := MorphismProperty.Over.homMk W.ι rfl
  let Z₃ : t.base.left.Etale := Scheme.Etale.mk ((l₅ ⁻¹ᵁ W).ι ≫ Z₄.hom)
  let β₃ : Z₃ ⟶ Z₄ := MorphismProperty.Over.homMk (l₅ ⁻¹ᵁ W).ι rfl
  let l : Z₃.left ⟶ Z₁.left := l₅ ∣_ W
  have hlW : l ≫ β₁.left = β₃.left ≫ l₅ := morphismRestrict_ι l₅ W
  have hl : l ≫ Z₁.hom = Z₃.hom ≫ t.base.hom := by
    change l ≫ W.ι ≫ Z₅.hom = ((l₅ ⁻¹ᵁ W).ι ≫ Z₄.hom) ≫ t.base.hom
    rw [Category.assoc, ← hl₅, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Z₅.hom) hlW
  let b : Z₃ ⟶ T := β₃ ≫ b₄
  let z₃ : Z₃.left := ⟨z₄, hzW⟩
  have hz₃ : b.left z₃ = y' := (Scheme.Hom.comp_apply β₃.left b₄.left z₃).trans hz₄
  let ε : ((Scheme.Etale.pullback f).op ⋙ E.obj).obj (op Z₁) := ((Scheme.Etale.pullback f).op ⋙ E.obj).map β₁.op ε₅
  have hε : ((Scheme.Etale.pullback t.proj).op ⋙ E'.obj).map b.op ε₀ = (Ψ.pushSquare hsq.w).app l hl ε := by
    refine Eq.trans ?_ ((Ψ.pushSquare hsq.w).map_app_eq l₅ hl₅ β₃ β₁ l hl hlW ε₅)
    rw [← hε₅, ← Functor.map_comp_apply, ← op_comp]
  let B := (Scheme.Etale.pullback f).obj Z₁
  let M := (Scheme.Etale.pullback t.proj).obj Z₃
  let δ : M.left ⟶ B.left := SectionMap.directImageMap hsq.w l hl
  have hδ : δ ≫ B.hom = M.hom ≫ (p.obj t.obj).hom := SectionMap.directImageMap_hom hsq.w l hl
  have hε' : E'.obj.map ((Scheme.Etale.pullback t.proj).map b).op ε₀ = Ψ.app δ hδ ε := hε
  -- the decorated objects
  choose z za d m hm hmε using exists_scls_eq hp (𝓓 := 𝓓) (x := x) (U := B) ε
  have hmε' (y : B.left) : E.obj.map ((z y).toU (m y)).op ε = zcls hp (za y) (d y) := hmε y
  have hrel (y y₁ : B.left) (T : Over X) (hT : Etale T.hom) (n : T ⟶ p.obj (z y).obj) (n' : T ⟶ p.obj (z y₁).obj) (h : n ≫ m y = n' ≫ m y₁) :
      𝓓.Rel T (d y) n (d y₁) n' := by
    let UT : X.Etale := Scheme.Etale.mk T.hom
    let ν : UT ⟶ (z y).U := MorphismProperty.Over.homMk n.left (Over.w n)
    let ν' : UT ⟶ (z y₁).U := MorphismProperty.Over.homMk n'.left (Over.w n')
    have hν : ν ≫ (z y).toU (m y) = ν' ≫ (z y₁).toU (m y₁) := MorphismProperty.Over.Hom.ext (congrArg (fun r ↦ r.left) h)
    have h₁ : E.obj.map ν.op (zcls hp (za y) (d y)) = E.obj.map ν'.op (zcls hp (za y₁) (d y₁)) := by
      rw [← hmε', ← hmε', ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hν]
    have h₂ := (scls_eq_iff hp _ _).1 ((map_scls hp ν _).symm.trans (h₁.trans (map_scls hp ν' _)))
    have h₃ : overMap ν ≫ (z y).n = n := Over.OverMorphism.ext (Category.comp_id n.left)
    have h₄ : overMap ν' ≫ (z y₁).n = n' := Over.OverMorphism.ext (Category.comp_id n'.left)
    change 𝓓.Rel T (d y) (overMap ν ≫ (z y).n) (d y₁) (overMap ν' ≫ (z y₁).n) at h₂
    rwa [h₃, h₄] at h₂
  let F : DescentFamily 𝓓 B := ⟨B.left, z, d, m, fun y ↦ ⟨y, hm y⟩, hrel⟩
  refine ⟨Z₃, z₃, Z₁, l, hl, F, ?_, hWa, fun w₀ ↦ ?_⟩
  · have hb : b.left = Z₃.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
    rw [← hb]
    exact hz₃
  -- a chart near the point, and a decorated object near its image
  let w : M.left := resLeft hp t.obj M w₀
  obtain ⟨i, n, hn⟩ := hcov (M.hom w)
  obtain ⟨n₀, hn₁, hn₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := (c i).N.hom) (g := M.hom) n w hn
  let P := Scheme.Etale.fibreProd (c i).N M
  let π₁ : P ⟶ (c i).N := Scheme.Etale.fibreFst _ _
  let π₂ : P ⟶ M := Scheme.Etale.fibreSnd _ _
  have hn₁' : π₁.left n₀ = n := hn₁
  have hn₂' : π₂.left n₀ = w := hn₂
  have hk : (π₂.left ≫ δ) ≫ B.hom = P.hom ≫ (p.obj t.obj).hom := Scheme.Etale.comp_hom_eq π₂ hδ
  obtain ⟨q, hq⟩ := hm (δ w)
  obtain ⟨P₁, b₁, k₁, n₁, hk₁, hkb, hn₃, -⟩ := Scheme.Etale.exists_lift_of_apply_eq (π₂.left ≫ δ) hk ((z (δ w)).toU (m (δ w))) n₀ q (by
    rw [Scheme.Hom.comp_apply, hn₂']
    exact hq)
  have hkb' : k₁ ≫ (m (δ w)).left = (b₁ ≫ π₂).left ≫ δ := hkb.trans (Category.assoc _ _ _).symm
  -- the sections agree
  let y := δ w
  have e₁ : Ψ.app (arrowMap hp (resMap hp t.obj (b₁ ≫ π₁) ≫ (c i).φ)) (arrowMap_hom hp _) (zcls hp (c i).a (c i).d) =
      Ψ.app k₁ hk₁ (zcls hp (za y) (d y)) := by
    rw [← hs, ← hmε', ← hε₀, ← Functor.map_comp_apply, ← op_comp]
    refine Eq.trans ?_ (Ψ.map_app_eq δ hδ (b₁ ≫ π₂) ((z y).toU (m y)) k₁ hk₁ hkb' ε)
    rw [← hε', ← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun r : P₁ ⟶ O ↦ E'.obj.map r.op ε₀) ?_
    have hO : IsIso O.hom := inferInstanceAs (IsIso (pullback.snd (𝟙 t.base.left) t.proj))
    have hw (g : P₁ ⟶ O) : g.left ≫ O.hom = P₁.hom := MorphismProperty.Over.w g
    exact MorphismProperty.Over.Hom.ext ((cancel_mono O.hom).1 ((hw _).trans (hw _).symm))
  obtain ⟨t', ρ, hρ, ⟨u₀, hu₀⟩, ψ, hψ, hg⟩ := etaleLocally_exists_germEq hp HΨ (resMap hp t.obj (b₁ ≫ π₁) ≫ (c i).φ) k₁ hk₁ e₁ ((inv (resLeft hp t.obj P₁)) n₁)
  have hres : Etale (p.map (resMap hp t.obj (b₁ ≫ π₂))).left := etale_resMap hp t.obj _
  refine ⟨t', ρ ≫ resMap hp t.obj (b₁ ≫ π₂), ?_, ⟨u₀, ?_⟩, y, ψ, i, ρ ≫ resMap hp t.obj (b₁ ≫ π₁), ?_, ?_, ?_⟩
  · rw [p.map_comp, Over.comp_left]
    infer_instance
  · rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_apply, hu₀]
    apply (resLeft hp t.obj M).injective
    have hv (v : (p.obj (res hp t.obj P₁)).left) : resLeft hp t.obj M ((p.map (resMap hp t.obj (b₁ ≫ π₂))).left v) =
        (b₁ ≫ π₂).left (resLeft hp t.obj P₁ v) := by
      rw [← Scheme.Hom.comp_apply, resMap_left, Scheme.Hom.comp_apply]
    refine (hv _).trans ?_
    rw [resLeft_inv_apply]
    change (b₁.left ≫ π₂.left) n₁ = w
    rw [Scheme.Hom.comp_apply, hn₃, hn₂']
  · have h₁ := resMap_left hp t.obj (b₁ ≫ π₂)
    have h₂ : ((p.map ρ).left ≫ resLeft hp t.obj P₁ ≫ k₁) ≫ (m y).left = (p.map ρ).left ≫ (resLeft hp t.obj P₁ ≫ (b₁ ≫ π₂).left) ≫ δ := by
      simp only [Category.assoc]
      exact congrArg (fun r ↦ (p.map ρ).left ≫ resLeft hp t.obj P₁ ≫ r) hkb'
    refine ((congrArg (· ≫ (m y).left) hψ).trans h₂).trans ((congrArg (fun r ↦ (p.map ρ).left ≫ r ≫ δ) h₁.symm).trans ?_)
    rw [p.map_comp, Over.comp_left]
    exact (congrArg ((p.map ρ).left ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
  · rw [Category.assoc, Category.assoc, resMap_hom, resMap_hom]
  · rw [Category.assoc]
    exact hg

end Main

end SGA.SGA1.ExposeXIII.BigStack
