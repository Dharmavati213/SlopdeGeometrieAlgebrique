/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.CartierDualTorsors

/-!
# SGA 1, Exposé XI.6.11: from homomorphisms to the Picard functor to torsors

The setting is the one of `CartierDualTorsors`: `D` is a commutative group, `M` is a commutative sheaf of groups (`𝔾_m` in the
application), and `G` is the sheaf of homomorphisms from `D` to `M`.

* `OverTorsor.exists_glue_pt`: points of a torsor can be glued.
* `OverTorsor.MulData.IsMulSection`: a section of a multiplicative line bundle `L` over `T × D` that respects the product.
* `OverTorsor.MulData.mulTorsor`: these sections form a `G`-torsor over `S`, if they exist locally.
* `OverTorsor.MulData.pairClass_mulTorsor`: the line bundle of this torsor is `L`.
* `surjective_toPicHom`: the map `H¹(S, G) → Hom(D, Pic_S)` is surjective, under the hypotheses that hold in XI.6.11.
-/

universe w v u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {M : Cᵒᵖ ⥤ GrpCat.{w}}

namespace OverTorsor

/-- Compatible points of a torsor over the members of a covering come from one point. -/
theorem exists_glue_pt {X : C} {Q : OverTorsor J M X} {T : C} {p : T ⟶ X} {R : Sieve T} (hR : R ∈ J T)
    (y : ∀ ⦃V : C⦄ (f : V ⟶ T), R f → Q.pt (f ≫ p))
    (hy : ∀ ⦃V W : C⦄ (f : V ⟶ T) (hf : R f) (g : W ⟶ V),
      Q.res g (Category.assoc g f p).symm (y f hf) = y (g ≫ f) (R.downward_closed hf g)) :
    ∃ z : Q.pt p, ∀ ⦃V : C⦄ (f : V ⟶ T) (hf : R f), Q.res f rfl z = y f hf := by
  let R' : Sieve (Over.mk p) := (Sieve.overEquiv (Over.mk p)).symm R
  have hmem {V : Over X} (a : V ⟶ Over.mk p) (ha : R' a) : R a.left := (Sieve.overEquiv_symm_iff _ _).1 ha
  have hw {V : Over X} (a : V ⟶ Over.mk p) : 𝟙 V.left ≫ a.left ≫ p = V.hom := by
    rw [Category.id_comp]; exact Over.w a
  let x : Presieve.FamilyOfElements Q.obj (R' : Presieve (Over.mk p)) := fun V a ha ↦
    Q.res (𝟙 V.left) (hw a) (y a.left (hmem a ha))
  have hx : x.SieveCompatible := by
    intro V W a b ha
    change Q.res (𝟙 W.left) (hw (b ≫ a)) (y (b ≫ a).left _) =
      Q.res b.left (Over.w b) (Q.res (𝟙 V.left) (hw a) (y a.left (hmem a ha)))
    have h := hy a.left (hmem a ha) b.left
    have e : (b ≫ a).left = b.left ≫ a.left := rfl
    have h₁ : y (b ≫ a).left (hmem _ (R'.downward_closed ha b)) = y (b.left ≫ a.left) (R.downward_closed (hmem a ha) _) :=
      rfl
    rw [h₁, ← h]
    have hc : (𝟙 W.left ≫ b.left) ≫ a.left ≫ p = W.hom := by
      rw [Category.id_comp, ← Category.assoc]; exact Over.w (b ≫ a)
    rw [res_res (h'' := hc), res_res (h'' := by rw [Category.comp_id, ← hc, Category.id_comp])]
    exact res_congr _ (by rw [Category.id_comp, Category.comp_id]) _
  obtain ⟨z, hz, -⟩ := Q.isSheaf R' (J.overEquiv_symm_mem_over (Over.mk p) R hR) x
    ((Presieve.compatible_iff_sieveCompatible _).2 hx)
  refine ⟨z, fun V f hf ↦ ?_⟩
  let a : Over.mk (f ≫ p) ⟶ Over.mk p := Over.homMk f
  have ha : R' a := (Sieve.overEquiv_symm_iff _ _).2 hf
  have h := hz a ha
  exact h.trans (res_id _ _)

variable [CartesianMonoidalCategory C] {S D : C} [GrpObj D] {L : OverTorsor J M (S ⊗ D)}

/-- The value at a point of a section of `L` over `T × D`. -/
def secVal {T T' : C} {s : T ⟶ S} (τ : L.pt (s ▷ D)) (t : T' ⟶ T) {s' : T' ⟶ S} (hs : t ≫ s = s') (d : T' ⟶ D) : L.at s' d :=
  L.res (lift t d) (by rw [lift_whiskerRight, hs]) τ

omit [GrpObj D] in
lemma resAt_secVal {T T' T'' : C} {s : T ⟶ S} (τ : L.pt (s ▷ D)) (t : T' ⟶ T) {s' : T' ⟶ S} (hs : t ≫ s = s') (d : T' ⟶ D)
    (a : T'' ⟶ T') {s'' : T'' ⟶ S} (hs' : a ≫ s' = s'') {d' : T'' ⟶ D} (hd : a ≫ d = d') :
    L.resAt a hs' hd (secVal τ t hs d) = secVal τ (a ≫ t) (by rw [Category.assoc, hs, hs']) d' := by
  subst hd
  have h : (a ≫ lift t d) ≫ s ▷ D = lift s'' (a ≫ d) := by rw [Category.assoc, lift_whiskerRight, hs, comp_lift, hs']
  refine (res_res (Q := L) (lift t d) _ a _ τ h).trans ?_
  exact res_congr h (comp_lift _ _ _) _

omit [GrpObj D] in
lemma secVal_res {T T' T'' : C} {s : T ⟶ S} (τ : L.pt (s ▷ D)) (a : T' ⟶ T) {s' : T' ⟶ S} (ha : a ≫ s = s')
    (ha' : a ▷ D ≫ s ▷ D = s' ▷ D) (t : T'' ⟶ T') {s'' : T'' ⟶ S} (hs : t ≫ s' = s'') (d : T'' ⟶ D) :
    secVal (L.res (a ▷ D) ha' τ) t hs d = secVal τ (t ≫ a) (by rw [Category.assoc, ha, hs]) d := by
  have h : (lift t d ≫ a ▷ D) ≫ s ▷ D = lift s'' d := by
    rw [lift_whiskerRight, lift_whiskerRight, Category.assoc, ha, hs]
  refine (res_res (Q := L) (a ▷ D) _ (lift t d) _ τ h).trans ?_
  exact res_congr h (lift_whiskerRight _ _ _) _

omit [GrpObj D] in
lemma secVal_smul {T T' : C} {s : T ⟶ S} (m : M.obj (op (T ⊗ D))) (τ : L.pt (s ▷ D)) (t : T' ⟶ T) {s' : T' ⟶ S}
    (hs : t ≫ s = s') (d : T' ⟶ D) : secVal (m • τ) t hs d = ev m t d • secVal τ t hs d :=
  res_smul _ _ _ _

namespace MulData

variable (μL : L.MulData)

/-- A section of `L` over `T × D` that respects the product. -/
def IsMulSection {T : C} {s : T ⟶ S} (τ : L.pt (s ▷ D)) : Prop :=
  ∀ ⦃T' : C⦄ (t : T' ⟶ T) (s' : T' ⟶ S) (hs : t ≫ s = s') (d d' e : T' ⟶ D) (h : d * d' = e),
    μL.mul s' h (secVal τ t hs d) (secVal τ t hs d') = secVal τ t hs e

variable {μL}

lemma IsMulSection.res {T T' : C} {s : T ⟶ S} {τ : L.pt (s ▷ D)} (hτ : μL.IsMulSection τ) (a : T' ⟶ T) {s' : T' ⟶ S}
    (ha : a ≫ s = s') (ha' : a ▷ D ≫ s ▷ D = s' ▷ D) : μL.IsMulSection (L.res (a ▷ D) ha' τ) := by
  intro T'' t s'' hs d d' e h
  rw [secVal_res τ a ha, secVal_res τ a ha, secVal_res τ a ha]
  exact hτ _ _ _ d d' e h

variable [IsCommSheaf J M]

lemma IsMulSection.smul {T : C} {s : T ⟶ S} {τ : L.pt (s ▷ D)} (hτ : μL.IsMulSection τ) {m : M.obj (op (T ⊗ D))}
    (hm : IsMult m) : μL.IsMulSection (m • τ) := by
  intro T' t s' hs d d' e h
  rw [secVal_smul, secVal_smul, secVal_smul, μL.smul_mul, hτ t s' hs d d' e h, ← h, hm]

lemma IsMulSection.isMult {T : C} {s : T ⟶ S} {τ : L.pt (s ▷ D)} (hτ : μL.IsMulSection τ) {m : M.obj (op (T ⊗ D))}
    (hτ' : μL.IsMulSection (m • τ)) : IsMult m := by
  intro T' t d d'
  have h₁ := hτ' t _ rfl d d' _ rfl
  rw [secVal_smul, secVal_smul, secVal_smul, μL.smul_mul, hτ t _ rfl d d' _ rfl] at h₁
  exact (smul_left_inj h₁).symm

variable (μL) {G : Cᵒᵖ ⥤ GrpCat.{w}} [IsCommSheaf J G] (θ : G ≅ dualGroup J M D)

/-- The sections of `L` that respect the product, as a presheaf on `S`. -/
def mulPresheaf : (Over S)ᵒᵖ ⥤ Type w where
  obj U := {τ : L.pt (U.unop.hom ▷ D) // μL.IsMulSection τ}
  map {U V} a := ↾fun τ ↦ ⟨L.res (a.unop.left ▷ D) (by rw [← comp_whiskerRight, Over.w]) τ.1,
    τ.2.res a.unop.left (Over.w a.unop) _⟩
  map_id U := by
    ext τ
    have h : 𝟙 U.unop.left ▷ D ≫ U.unop.hom ▷ D = U.unop.hom ▷ D := by
      rw [id_whiskerRight, Category.id_comp]
    exact (res_congr h (id_whiskerRight _ _) τ.1).trans (res_id _ _)
  map_comp {U V W} a b := by
    ext τ
    have h : b.unop.left ▷ D ≫ a.unop.left ▷ D ≫ U.unop.hom ▷ D = W.unop.hom ▷ D := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, Over.w a.unop, Over.w b.unop]
    have h' : (b.unop.left ▷ D ≫ a.unop.left ▷ D) ≫ U.unop.hom ▷ D = W.unop.hom ▷ D := by rw [Category.assoc, h]
    refine Eq.symm ((res_res (Q := L) _ _ _ _ τ.1 h').trans ?_)
    exact res_congr h' (comp_whiskerRight _ _ _).symm _

/-- The value of the pairing with a point of `G`, as a section of `M` over `T × D`. -/
def dualSec {T : C} (g : G.obj (op T)) : M.obj (op (T ⊗ D)) := (show dualSubgroup J M D T from θ.hom.app (op T) g).1

omit [IsCommSheaf J G] in
lemma isMult_dualSec {T : C} (g : G.obj (op T)) : IsMult (dualSec θ g) :=
  (show dualSubgroup J M D T from θ.hom.app (op T) g).2

omit [IsCommSheaf J G] in
lemma map_dualSec {T T' : C} (a : T' ⟶ T) (g : G.obj (op T)) :
    M.map (a ▷ D).op (dualSec θ g) = dualSec θ (G.map a.op g) := by
  have h : θ.hom.app (op T') (G.map a.op g) = (dualGroup J M D).map a.op (θ.hom.app (op T) g) :=
    NatTrans.naturality_apply θ.hom a.op g
  exact (congrArg Subtype.val h).symm

omit [IsCommSheaf J G] in
lemma exists_dualSec_eq {T : C} {m : M.obj (op (T ⊗ D))} (hm : IsMult m) : ∃ g : G.obj (op T), dualSec θ g = m := by
  let z : (dualGroup J M D).obj (op T) := (⟨m, hm⟩ : dualSubgroup J M D T)
  refine ⟨θ.inv.app (op T) z, ?_⟩
  have h : θ.hom.app (op T) (θ.inv.app (op T) z) = z := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, θ.inv_hom_id]; rfl
  exact congrArg Subtype.val h

omit [IsCommSheaf J G] in
lemma dualSec_injective {T : C} {g g' : G.obj (op T)} (h : dualSec θ g = dualSec θ g') : g = g' := by
  have h' (z : G.obj (op T)) : θ.inv.app (op T) (θ.hom.app (op T) z) = z := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, θ.hom_inv_id]; rfl
  have e : θ.hom.app (op T) g = θ.hom.app (op T) g' := Subtype.ext h
  rw [← h' g, ← h' g', e]

/-- Sections that respect the product can be glued. -/
theorem isSheaf_mulPresheaf : Presieve.IsSheaf (J.over S) (mulPresheaf μL) := by
  intro U R hR x hx
  let p : U.left ⊗ D ⟶ S ⊗ D := U.hom ▷ D
  let R₀ : Sieve U.left := Sieve.overEquiv U R
  have hR₀ : R₀ ∈ J U.left := hR
  -- the members of the family
  let el {V : C} (a : V ⟶ U.left) (ha : R₀ a) : {τ : L.pt ((a ≫ U.hom) ▷ D) // μL.IsMulSection τ} :=
    x (Over.homMk a : Over.mk (a ≫ U.hom) ⟶ U) ((Sieve.overEquiv_iff _ _).1 ha)
  have hel {V W : C} (a : V ⟶ U.left) (ha : R₀ a) (b : W ⟶ V) (c : W ⟶ U.left) (hc : b ≫ a = c) (hc' : R₀ c)
      (h : b ▷ D ≫ (a ≫ U.hom) ▷ D = (c ≫ U.hom) ▷ D) : L.res (b ▷ D) h (el a ha).1 = (el c hc').1 := by
    subst hc
    let b' : Over.mk ((b ≫ a) ≫ U.hom) ⟶ Over.mk (a ≫ U.hom) := Over.homMk b (by simp)
    have e := (Presieve.compatible_iff_sieveCompatible _).1 hx (Over.homMk a : Over.mk (a ≫ U.hom) ⟶ U) b'
      ((Sieve.overEquiv_iff _ _).1 ha)
    have e' : b' ≫ (Over.homMk a : Over.mk (a ≫ U.hom) ⟶ U) = (Over.homMk (b ≫ a) : Over.mk ((b ≫ a) ≫ U.hom) ⟶ U) :=
      rfl
    exact (congrArg Subtype.val e).symm
  let R₁ : Sieve (U.left ⊗ D) := R₀.pullback (fst U.left D)
  have hR₁ : R₁ ∈ J (U.left ⊗ D) := J.pullback_stable _ hR₀
  have hlift {V : C} (f : V ⟶ U.left ⊗ D) : lift (𝟙 V) (f ≫ snd _ _) ≫ ((f ≫ fst _ _) ≫ U.hom) ▷ D = f ≫ p := by
    rw [lift_whiskerRight, Category.id_comp]
    ext1 <;> simp [p]
  let y ⦃V : C⦄ (f : V ⟶ U.left ⊗ D) (hf : R₁ f) : L.pt (f ≫ p) :=
    L.res (lift (𝟙 V) (f ≫ snd _ _)) (hlift f) (el (f ≫ fst _ _) hf).1
  obtain ⟨z, hz⟩ := exists_glue_pt (Q := L) (p := p) hR₁ y (by
    intro V W f hf g
    have hb : g ▷ D ≫ ((f ≫ fst _ _) ≫ U.hom) ▷ D = (((g ≫ f) ≫ fst _ _) ≫ U.hom) ▷ D := by
      rw [← comp_whiskerRight, ← Category.assoc, ← Category.assoc]
    have e := hel (f ≫ fst _ _) hf g ((g ≫ f) ≫ fst _ _) (Category.assoc _ _ _).symm (R₁.downward_closed hf g) hb
    change L.res g _ (L.res (lift (𝟙 V) (f ≫ snd _ _)) (hlift f) (el (f ≫ fst _ _) hf).1) =
      L.res (lift (𝟙 W) ((g ≫ f) ≫ snd _ _)) (hlift (g ≫ f)) (el ((g ≫ f) ≫ fst _ _) (R₁.downward_closed hf g)).1
    rw [← e, res_res (h'' := by rw [Category.assoc, hlift, Category.assoc]),
      res_res (h'' := by rw [Category.assoc, hb, hlift])]
    refine res_congr _ ?_ _
    rw [lift_whiskerRight, comp_lift, Category.comp_id, Category.id_comp, Category.assoc])
  have hzel {V : C} (a : V ⟶ U.left) (ha : R₀ a) (h : a ▷ D ≫ p = (a ≫ U.hom) ▷ D) :
      L.res (a ▷ D) h z = (el a ha).1 := by
    have hf : R₁ (a ▷ D) := by
      change R₀ (a ▷ D ≫ fst _ _)
      rw [whiskerRight_fst]
      exact R₀.downward_closed ha _
    have hb : fst V D ▷ D ≫ (a ≫ U.hom) ▷ D = ((a ▷ D ≫ fst _ _) ≫ U.hom) ▷ D := by
      rw [← comp_whiskerRight, whiskerRight_fst, Category.assoc]
    have e := hel a ha (fst V D) (a ▷ D ≫ fst _ _) (whiskerRight_fst _ _).symm hf hb
    have e₁ := hz (a ▷ D) hf
    have e₂ : L.res (a ▷ D) h z = L.res (𝟙 _) (by rw [Category.id_comp, h]) (L.res (a ▷ D) rfl z) := by
      rw [res_res (h'' := by rw [Category.id_comp, h])]
      exact res_congr _ (Category.id_comp _).symm _
    rw [e₂, e₁]
    change L.res _ _ (L.res _ _ _) = _
    rw [← e, res_res (h'' := by rw [Category.id_comp, hlift, h]), res_res (h'' := by
      rw [Category.assoc, hb, Category.id_comp, hlift, h])]
    refine (res_congr _ ?_ _).trans (res_id (Category.id_comp _) _)
    rw [Category.id_comp, lift_whiskerRight, Category.id_comp, whiskerRight_snd, lift_fst_snd]
  have hzmul : μL.IsMulSection z := by
    intro T t s' hs d d' e h
    refine pt_ext _ (J.pullback_stable t hR₀) fun V f hf ↦ ?_
    have hf' : R₀ (f ≫ t) := hf
    have hh : (f ≫ d) * (f ≫ d') = f ≫ e := by rw [← MonObj.comp_mul, h]
    have hs' : (f ≫ t) ≫ U.hom = f ≫ s' := by rw [Category.assoc, hs]
    have key (d : T ⟶ D) : L.resAt f (s' := f ≫ s') rfl rfl (secVal z t hs d) =
        secVal (el (f ≫ t) hf').1 (𝟙 V) (by rw [Category.id_comp, hs']) (f ≫ d) := by
      rw [resAt_secVal, ← hzel (f ≫ t) hf' (by rw [← comp_whiskerRight]),
        secVal_res z (f ≫ t) rfl]
      congr 1
      rw [Category.id_comp]
    have e₁ : ∀ w w' : L.at s' e, L.resAt f (s' := f ≫ s') rfl rfl w = L.resAt f (s' := f ≫ s') rfl rfl w' →
        L.res f rfl w = L.res f rfl w' := by
      intro w w' hw
      have := congrArg (L.res (𝟙 V) (by rw [Category.id_comp, comp_lift] :
        𝟙 V ≫ lift (f ≫ s') (f ≫ e) = f ≫ lift s' e)) hw
      rw [res_res (h'' := by rw [Category.id_comp]), res_res (h'' := by rw [Category.id_comp]),
        res_congr _ (Category.id_comp _), res_congr _ (Category.id_comp _)] at this
      exact this
    refine e₁ _ _ ?_
    rw [μL.mul_res f h rfl rfl rfl rfl hh, key, key, key]
    exact (el (f ≫ t) hf').2 _ _ _ _ _ _ hh
  refine ⟨⟨z, hzmul⟩, fun V a ha ↦ ?_, fun z' hz' ↦ Subtype.ext ?_⟩
  · refine Subtype.ext ?_
    have ha' : R₀ a.left := (Sieve.overEquiv_iff _ _).2 (by
      let i : Over.mk (a.left ≫ U.hom) ⟶ V := Over.homMk (𝟙 _) (by simp)
      have hi : i ≫ a = (Over.homMk a.left : Over.mk (a.left ≫ U.hom) ⟶ U) :=
        Over.OverMorphism.ext (Category.id_comp _)
      exact hi ▸ R.downward_closed ha i)
    have hw : (a.left ≫ U.hom) = V.hom := Over.w a
    have e₁ := hzel a.left ha' (comp_whiskerRight _ _ _).symm
    let i : V ⟶ Over.mk (a.left ≫ U.hom) := Over.homMk (𝟙 _) (by simp)
    have e₂ := (Presieve.compatible_iff_sieveCompatible _).1 hx (Over.homMk a.left : Over.mk (a.left ≫ U.hom) ⟶ U) i
      ((Sieve.overEquiv_iff _ _).1 ha')
    have e₃ : i ≫ (Over.homMk a.left : Over.mk (a.left ≫ U.hom) ⟶ U) = a := by
      ext
      exact Category.id_comp _
    have e₄ : x a ha = x (i ≫ (Over.homMk a.left : Over.mk (a.left ≫ U.hom) ⟶ U))
        (R.downward_closed ((Sieve.overEquiv_iff _ _).1 ha') i) := by
      congr 1
      exact e₃.symm
    rw [e₄, e₂]
    have h₁ : 𝟙 V.left ▷ D ≫ (a.left ≫ U.hom) ▷ D = V.hom ▷ D := by rw [hw, id_whiskerRight, Category.id_comp]
    have h₂ : (𝟙 V.left ▷ D ≫ a.left ▷ D) ≫ U.hom ▷ D = V.hom ▷ D := by
      rw [Category.assoc, ← comp_whiskerRight, h₁]
    have h₃ : a.left ▷ D ≫ U.hom ▷ D = V.hom ▷ D := by rw [← comp_whiskerRight, hw]
    have h₄ : L.res (𝟙 V.left ▷ D) h₁ (el a.left ha').1 = L.res (a.left ▷ D) h₃ z := by
      rw [← e₁, res_res (h'' := h₂)]
      exact res_congr h₂ (by rw [id_whiskerRight, Category.id_comp]) _
    exact h₄.symm
  · refine pt_ext R₁ hR₁ fun V f hf ↦ ?_
    rw [hz f hf]
    have hf' : R₀ (f ≫ fst _ _) := hf
    have e := congrArg Subtype.val (hz' (Over.homMk (f ≫ fst _ _) : Over.mk ((f ≫ fst _ _) ≫ U.hom) ⟶ U)
      ((Sieve.overEquiv_iff _ _).1 hf'))
    let z₁ : L.pt p := z'.1
    have h₁ : (f ≫ fst _ _) ▷ D ≫ p = ((f ≫ fst _ _) ≫ U.hom) ▷ D := (comp_whiskerRight _ _ _).symm
    have e' : L.res ((f ≫ fst _ _) ▷ D) h₁ z₁ = (el (f ≫ fst _ _) hf').1 := e
    have h₂ : (lift (𝟙 V) (f ≫ snd _ _) ≫ (f ≫ fst _ _) ▷ D) ≫ p = f ≫ p := by rw [Category.assoc, h₁, hlift]
    have h₃ : L.res f rfl z₁ = L.res (lift (𝟙 V) (f ≫ snd _ _)) (hlift f) (el (f ≫ fst _ _) hf).1 := by
      rw [← e', res_res (h'' := h₂)]
      refine res_congr rfl ?_ _
      rw [lift_whiskerRight, Category.id_comp]
      ext1 <;> simp
    exact h₃

/-- The sections of `L` that respect the product form a `G`-torsor over `S`, if they exist locally. -/
def mulTorsor (hloc : ∀ ⦃T : C⦄ (s : T ⟶ S), ∃ R ∈ J T, ∀ ⦃V : C⦄ (f : V ⟶ T), R f →
    ∃ τ : L.pt ((f ≫ s) ▷ D), μL.IsMulSection τ) : OverTorsor J G S where
  obj := mulPresheaf μL
  isSheaf := isSheaf_mulPresheaf μL
  smul U g τ := ⟨(dualSec θ (T := U.unop.left) g • τ.1 : L.pt _), τ.2.smul (isMult_dualSec θ _)⟩
  one_smul U τ := by
    refine Subtype.ext ?_
    have h : dualSec θ (T := U.unop.left) (1 : G.obj (op U.unop.left)) = 1 := by
      rw [dualSec, map_one]; rfl
    change (dualSec θ (T := U.unop.left) (1 : G.obj (op U.unop.left)) • τ.1 : L.pt _) = τ.1
    rw [h, one_smul]
  mul_smul U g g' τ := by
    refine Subtype.ext ?_
    let g₁ : G.obj (op U.unop.left) := g
    let g₁' : G.obj (op U.unop.left) := g'
    have h : dualSec θ (g₁ * g₁') = dualSec θ g₁ * dualSec θ g₁' := by
      rw [dualSec, map_mul]; rfl
    change (dualSec θ (g₁ * g₁') • τ.1 : L.pt _) = dualSec θ g₁ • dualSec θ g₁' • τ.1
    rw [h, mul_smul]
  map_smul {U V} a g τ := by
    refine Subtype.ext ?_
    refine (res_smul _ _ _ _).trans ?_
    rw [map_dualSec]
    rfl
  existsUnique_smul U τ τ' := by
    obtain ⟨m, hm⟩ := exists_smul τ.1 τ'.1
    have hm' : IsMult m := τ.2.isMult (by rw [hm]; exact τ'.2)
    obtain ⟨g, hg⟩ := exists_dualSec_eq θ hm'
    refine ⟨g, Subtype.ext ?_, fun g' hg' ↦ dualSec_injective θ (T := U.unop.left) ?_⟩
    · change (dualSec θ g • τ.1 : L.pt _) = τ'.1
      rw [hg, hm]
    · have h := congrArg Subtype.val hg'
      change (dualSec θ (T := U.unop.left) g' • τ.1 : L.pt _) = τ'.1 at h
      rw [← hm] at h
      rw [smul_left_inj h, hg]
  locallyNonempty U := by
    obtain ⟨R, hR, hz⟩ := hloc U.hom
    refine ⟨(Sieve.overEquiv U).symm R, J.overEquiv_symm_mem_over U R hR, fun V a ha ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hz a.left ((Sieve.overEquiv_symm_iff _ _).1 ha)
    have hw : a.left ≫ U.hom = V.hom := Over.w a
    have key : ∀ (s : V.left ⟶ S), a.left ≫ U.hom = s → Nonempty {τ : L.pt (s ▷ D) // μL.IsMulSection τ} := by
      rintro s rfl
      exact ⟨τ, hτ⟩
    exact key _ hw

/-- The line bundle that comes from the torsor of the sections of `L` that respect the product is `L`. -/
theorem pairClass_mulTorsor (hloc : ∀ ⦃T : C⦄ (s : T ⟶ S), ∃ R ∈ J T, ∀ ⦃V : C⦄ (f : V ⟶ T), R f →
    ∃ τ : L.pt ((f ≫ s) ▷ D), μL.IsMulSection τ) :
    pairClass θ (snd S D) (sheafH1Map (fst S D) (mulTorsor μL θ hloc).cls) = L.cls := by
  rw [sheafH1Map_cls]
  refine (pairClass_cls_eq_iff θ (snd S D) (Torsor.overMap (fst S D) (mulTorsor μL θ hloc)) L).2 ⟨?_⟩
  have hl {T : C} (p : T ⟶ S ⊗ D) : lift (𝟙 T) (p ≫ snd S D) ≫ (p ≫ fst S D) ▷ D = p := by
    rw [lift_whiskerRight, Category.id_comp, ← comp_lift, lift_fst_snd, Category.comp_id]
  refine OverTorsor.ofPt (Q := Torsor.overMap (fst S D) (mulTorsor μL θ hloc)) (Q' := L) (pairHom θ (snd S D))
    (fun T p τ ↦ L.res (lift (𝟙 T) (p ≫ snd S D)) (hl p)
      (show {τ : L.pt ((p ≫ fst S D) ▷ D) // μL.IsMulSection τ} from τ).1) (fun T T' p a τ ↦ ?_) (fun T p g τ ↦ ?_)
  · let τ₁ : L.pt ((p ≫ fst S D) ▷ D) := (show {τ : L.pt ((p ≫ fst S D) ▷ D) // μL.IsMulSection τ} from τ).1
    have h₁ : a ▷ D ≫ (p ≫ fst S D) ▷ D = ((a ≫ p) ≫ fst S D) ▷ D := by rw [← comp_whiskerRight, Category.assoc]
    have h₂ : (lift (𝟙 T') ((a ≫ p) ≫ snd S D) ≫ a ▷ D) ≫ (p ≫ fst S D) ▷ D = a ≫ p := by
      rw [Category.assoc, h₁, hl]
    have h₃ : (a ≫ lift (𝟙 T) (p ≫ snd S D)) ≫ (p ≫ fst S D) ▷ D = a ≫ p := by rw [Category.assoc, hl]
    change L.res (lift (𝟙 T') ((a ≫ p) ≫ snd S D)) (hl (a ≫ p)) (L.res (a ▷ D) h₁ τ₁) =
      L.res a rfl (L.res (lift (𝟙 T) (p ≫ snd S D)) (hl p) τ₁)
    rw [res_res (h'' := h₂), res_res (h'' := h₃)]
    refine res_congr h₂ ?_ _
    rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id, Category.assoc]
  · let τ₁ : L.pt ((p ≫ fst S D) ▷ D) := (show {τ : L.pt ((p ≫ fst S D) ▷ D) // μL.IsMulSection τ} from τ).1
    change L.res (lift (𝟙 T) (p ≫ snd S D)) (hl p) (dualSec θ g • τ₁) =
      pair θ g (p ≫ snd S D) • L.res (lift (𝟙 T) (p ≫ snd S D)) (hl p) τ₁
    exact res_smul _ _ _ _

end MulData

/-- A map of torsors `pr₁₂^* L · pr₁₃^* L ⟶ (1 × law)^* L` gives products of points. -/
def mulDataOfHom [IsCommSheaf J M] (m : Torsor.HomOver
    (PresheafOfGroups.mulHom (IsCommSheaf.isCommutative_over J M (S ⊗ (D ⊗ D))))
    ((Torsor.overMap (S ◁ fst D D) L).prod (Torsor.overMap (S ◁ snd D D) L)) (Torsor.overMap (S ◁ μ[D]) L)) :
    L.MulData :=
  let m' {T : C} (p : T ⟶ S ⊗ (D ⊗ D)) (x : L.pt (p ≫ S ◁ fst D D)) (y : L.pt (p ≫ S ◁ snd D D)) :
      L.pt (p ≫ S ◁ μ[D]) := m.hom.app (op (Over.mk p)) (x, y)
  have hm'res {T T' : C} (p : T ⟶ S ⊗ (D ⊗ D)) (p' : T' ⟶ S ⊗ (D ⊗ D)) (a : T' ⟶ T) (ha : a ≫ p = p')
      (x : L.pt (p ≫ S ◁ fst D D)) (y : L.pt (p ≫ S ◁ snd D D)) (h₁ : a ≫ p ≫ S ◁ fst D D = p' ≫ S ◁ fst D D)
      (h₂ : a ≫ p ≫ S ◁ snd D D = p' ≫ S ◁ snd D D) (h₃ : a ≫ p ≫ S ◁ μ[D] = p' ≫ S ◁ μ[D]) :
      m' p' (L.res a h₁ x) (L.res a h₂ y) = L.res a h₃ (m' p x y) :=
    NatTrans.naturality_apply m.hom (Over.homMk a ha : Over.mk p' ⟶ Over.mk p).op
      ((x, y) : L.pt (p ≫ S ◁ fst D D) × L.pt (p ≫ S ◁ snd D D))
  have hm'smul {T : C} (p : T ⟶ S ⊗ (D ⊗ D)) (g g' : M.obj (op T)) (x : L.pt (p ≫ S ◁ fst D D))
      (y : L.pt (p ≫ S ◁ snd D D)) : m' p (g • x) (g' • y) = (g * g') • m' p x y :=
    m.map_smul (op (Over.mk p)) (g, g') (x, y)
  have hfst {T : C} (s : T ⟶ S) (d d' : T ⟶ D) : lift s d = lift s (lift d d') ≫ S ◁ fst D D := by simp
  have hsnd {T : C} (s : T ⟶ S) (d d' : T ⟶ D) : lift s d' = lift s (lift d d') ≫ S ◁ snd D D := by simp
  have hmul {T : C} (s : T ⟶ S) (d d' e : T ⟶ D) (h : d * d' = e) : lift s (lift d d') ≫ S ◁ μ[D] = lift s e := by
    rw [lift_whiskerLeft, ← Hom.mul_def, h]
  { mul {T} s {d d' e} h x y := L.res (𝟙 T) (by rw [Category.id_comp, hmul s d d' e h])
      (m' (lift s (lift d d')) (L.res (𝟙 T) (by rw [Category.id_comp, ← hfst]) x)
        (L.res (𝟙 T) (by rw [Category.id_comp, ← hsnd]) y))
    mul_res {T T'} a {s d d' e} h {s' d₁ d₁' e₁} hs hd hd' he h₁ x y := by
      subst hs hd hd' he
      have hp : a ≫ lift s (lift d d') = lift (a ≫ s) (lift (a ≫ d) (a ≫ d')) := by rw [comp_lift, comp_lift]
      have k₁ : a ≫ lift s (lift d d') ≫ S ◁ fst D D = lift (a ≫ s) (lift (a ≫ d) (a ≫ d')) ≫ S ◁ fst D D := by
        rw [← Category.assoc, hp]
      have k₂ : a ≫ lift s (lift d d') ≫ S ◁ snd D D = lift (a ≫ s) (lift (a ≫ d) (a ≫ d')) ≫ S ◁ snd D D := by
        rw [← Category.assoc, hp]
      have k₃ : a ≫ lift s (lift d d') ≫ S ◁ μ[D] = lift (a ≫ s) (lift (a ≫ d) (a ≫ d')) ≫ S ◁ μ[D] := by
        rw [← Category.assoc, hp]
      have key := hm'res (lift s (lift d d')) _ a hp (L.res (𝟙 T) (by rw [Category.id_comp, ← hfst]) x)
        (L.res (𝟙 T) (by rw [Category.id_comp, ← hsnd]) y) k₁ k₂ k₃
      have c₁ : (a ≫ 𝟙 T) ≫ lift s d = lift (a ≫ s) (lift (a ≫ d) (a ≫ d')) ≫ S ◁ fst D D := by
        rw [Category.comp_id, comp_lift, ← hfst]
      have c₂ : (a ≫ 𝟙 T) ≫ lift s d' = lift (a ≫ s) (lift (a ≫ d) (a ≫ d')) ≫ S ◁ snd D D := by
        rw [Category.comp_id, comp_lift, ← hsnd]
      have c₁' : (𝟙 T' ≫ a) ≫ lift s d = lift (a ≫ s) (lift (a ≫ d) (a ≫ d')) ≫ S ◁ fst D D := by
        rw [Category.id_comp, comp_lift, ← hfst]
      have c₂' : (𝟙 T' ≫ a) ≫ lift s d' = lift (a ≫ s) (lift (a ≫ d) (a ≫ d')) ≫ S ◁ snd D D := by
        rw [Category.id_comp, comp_lift, ← hsnd]
      have c₃ : (a ≫ 𝟙 T) ≫ lift s (lift d d') ≫ S ◁ μ[D] = lift (a ≫ s) (a ≫ e) := by
        rw [Category.comp_id, k₃, hmul _ _ _ _ h₁]
      have c₃' : (𝟙 T' ≫ a) ≫ lift s (lift d d') ≫ S ◁ μ[D] = lift (a ≫ s) (a ≫ e) := by
        rw [Category.id_comp, k₃, hmul _ _ _ _ h₁]
      rw [res_res (h'' := c₁), res_res (h'' := c₂)] at key
      change L.res a _ (L.res (𝟙 T) _ _) = L.res (𝟙 T') _ (m' _ (L.res (𝟙 T') _ (L.res a _ x))
        (L.res (𝟙 T') _ (L.res a _ y)))
      rw [res_res (h'' := c₃), res_res (h'' := c₁'), res_res (h'' := c₂'),
        res_congr c₁' (by rw [Category.comp_id, Category.id_comp] : 𝟙 T' ≫ a = a ≫ 𝟙 T),
        res_congr c₂' (by rw [Category.comp_id, Category.id_comp] : 𝟙 T' ≫ a = a ≫ 𝟙 T), key, res_res (h'' := c₃')]
      exact res_congr c₃ (by rw [Category.comp_id, Category.id_comp]) _
    smul_mul {T s d d' e} h g g' x y := by
      have hid (z : M.obj (op T)) : M.map (𝟙 T).op z = z := by rw [op_id, M.map_id]; rfl
      change L.res (𝟙 T) _ (m' _ (L.res (𝟙 T) _ (g • x)) (L.res (𝟙 T) _ (g' • y))) = _
      rw [res_smul, res_smul, hm'smul, res_smul, hid, hid, hid] }

end OverTorsor

section Surjective

open OverTorsor

variable [CartesianMonoidalCategory C] [BraidedCategory C] {S D : C} [GrpObj D] [IsCommMonObj D] [IsCommSheaf J M]
  {G : Cᵒᵖ ⥤ GrpCat.{w}} [IsCommSheaf J G] (θ : G ≅ dualGroup J M D) (s₀ : 𝟙_ C ⟶ S)

include s₀ in
/-- XI.6.11, surjectivity: every homomorphism from `D` to the Picard functor of `S` comes from a torsor under `G`. -/
theorem surjective_toPicHom (hD : ∀ Q : OverTorsor J M D, Nonempty (Q.pt (𝟙 D)))
    (hDD : ∀ Q : OverTorsor J M (D ⊗ D), Nonempty (Q.pt (𝟙 _)))
    (hS₂ : ∀ f : M.obj (op (S ⊗ (D ⊗ D))), ∃ f₀, f = M.map (snd S (D ⊗ D)).op f₀)
    (hS₃ : ∀ f : M.obj (op (S ⊗ (D ⊗ (D ⊗ D)))), ∃ f₀, f = M.map (snd S (D ⊗ (D ⊗ D))).op f₀)
    (hsplit : ∀ (L : OverTorsor J M (S ⊗ D)) (μL : L.MulData),
      (∀ ⦃T : C⦄ (s : T ⟶ S) {d d' e : T ⟶ D} (h : d * d' = e) (h' : d' * d = e) (x : L.at s d) (y : L.at s d'),
        μL.mul s h x y = μL.mul s h' y x) →
      (∀ ⦃T : C⦄ (s : T ⟶ S) {a b c ab bc e : T ⟶ D} (hab : a * b = ab) (hbc : b * c = bc) (h : ab * c = e)
        (h' : a * bc = e) (x : L.at s a) (y : L.at s b) (z : L.at s c),
        μL.mul s h (μL.mul s hab x y) z = μL.mul s h' x (μL.mul s hbc y z)) →
      ∀ ⦃T : C⦄ (s : T ⟶ S), ∃ R ∈ J T, ∀ ⦃V : C⦄ (f : V ⟶ T), R f →
        ∃ τ : L.pt ((f ≫ s) ▷ D), μL.IsMulSection τ) :
    Function.Surjective (toPicHom (S := S) θ) := by
  intro ψ
  obtain ⟨ℓ, hℓ⟩ := QuotientGroup.mk_surjective (ψ.app D (𝟙 D))
  obtain ⟨L, rfl⟩ := OverTorsor.cls_surjective ℓ
  -- the line bundle is multiplicative
  have hval {T : C} (d : T ⟶ D) : ψ.app T d = QuotientGroup.mk (sheafH1Map (S ◁ d) L.cls) := by
    have h := ψ.naturality d (𝟙 D)
    rw [Category.comp_id, ← hℓ] at h
    exact h
  have hprim : sheafH1Map (S ◁ fst D D) L.cls * sheafH1Map (S ◁ snd D D) L.cls = sheafH1Map (S ◁ μ[D]) L.cls := by
    have e : fst D D * snd D D = μ[D] := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have h := map_mul (ψ.app (D ⊗ D)) (fst D D) (snd D D)
    rw [e, hval, hval, hval, ← QuotientGroup.mk_mul] at h
    obtain ⟨c', hc'⟩ := QuotientGroup.eq.1 h
    obtain ⟨Q, rfl⟩ := OverTorsor.cls_surjective c'
    rw [(OverTorsor.cls_eq_one_iff Q).2 (hDD Q), map_one] at hc'
    exact (inv_mul_eq_one.1 hc'.symm).symm
  obtain ⟨m⟩ := (OverTorsor.mul_cls_eq_iff (Torsor.overMap (S ◁ fst D D) L) (Torsor.overMap (S ◁ snd D D) L)
    (Torsor.overMap (S ◁ μ[D]) L)).1 hprim
  let μ₀ : L.MulData := mulDataOfHom m
  -- normalize the product along `s₀`
  obtain ⟨σ₀⟩ := hD (Torsor.overMap (lift (toUnit D ≫ s₀) (𝟙 D)) L)
  let σ₁ : L.pt (𝟙 D ≫ lift (toUnit D ≫ s₀) (𝟙 D)) := σ₀
  let σ : L.at (toUnit D ≫ s₀) (𝟙 D) := L.res (𝟙 D) (by rw [Category.id_comp, Category.id_comp]) σ₁
  obtain ⟨μL, hn⟩ := μ₀.exists_normalized (IsCommSheaf.isCommutative J) σ
  have hcomm := fun ⦃T : C⦄ (s : T ⟶ S) {d d' e : T ⟶ D} (h : d * d' = e) (h' : d' * d = e) (x : L.at s d)
    (y : L.at s d') ↦ μL.comm IsCommSheaf.isSheaf (IsCommSheaf.isCommutative J) σ hn hS₂ s h h' x y
  have hassoc := fun ⦃T : C⦄ (s : T ⟶ S) {a b c ab bc e : T ⟶ D} (hab : a * b = ab) (hbc : b * c = bc) (h : ab * c = e)
    (h' : a * bc = e) (x : L.at s a) (y : L.at s b) (z : L.at s c) ↦
    μL.assoc IsCommSheaf.isSheaf (IsCommSheaf.isCommutative J) σ hn hS₃ s hab hbc h h' x y z
  have hloc := hsplit L μL hcomm hassoc
  refine ⟨(MulData.mulTorsor μL θ hloc).cls, PicHom.ext_of_id ?_⟩
  rw [toPicHom_app_id, MulData.pairClass_mulTorsor, hℓ]

end Surjective

end SGA.SGA1.ExposeXI
