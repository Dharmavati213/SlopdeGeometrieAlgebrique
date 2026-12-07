/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapTorsor
import SGA.Foundations.Etale.TorsorReduction

/-!
# Torsors with a section over a given covering, and a change of scheme

Let `m : T' ⟶ T`, and let `K` be étale over `T`. An étale `V` over `T` is covered by `K` if each of its points lies in the image of a
map `K ⟶ V` (`Etale.IsCoveredBy`).

* `SectionMap.bijective_family_of_isCoveredBy`: let `Θ` be a map of sections between sheaves of sets. If `A(K) → A'(K')` is bijective,
  with `K' = K ×_T T'`, then so is `A(V) → A'(V')` for `V` covered by `K`.
* `SectionMap.exists_torsor_of_section`: let `G ⟶ G'` be a map of sections between sheaves of groups, such that `G(K) → G'(K')` and
  `G(K × K) → G'(K' × K')` are bijective. A `G'`-torsor with a section over `K'` comes from a `G`-torsor with a section over `K`.
* `SectionMap.nonempty_iso_of_sections`: the `G`-torsor is unique.
-/

universe w u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}}

/-- Each point of `V` lies in the image of a map `K ⟶ V`. -/
def Etale.IsCoveredBy (K V : T.Etale) : Prop := ∀ v : V.left, ∃ s : K ⟶ V, v ∈ Set.range s.left

/-- The sieve of maps that factor through `K`. -/
lemma Etale.IsCoveredBy.mem {K V : T.Etale} (h : Etale.IsCoveredBy K V) :
    Sieve.generate (Presieve.ofArrows (fun _ : K ⟶ V ↦ K) fun s ↦ s) ∈ T.smallEtaleTopology V := by
  refine (mem_smallEtaleTopology_iff _ _).2 fun v ↦ ?_
  obtain ⟨s, k, hk⟩ := h v
  exact ⟨K, s, k, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk s), hk⟩

/-- A product of étale schemes covered by `K` is covered by `K`, if `K × K` is. -/
lemma Etale.IsCoveredBy.fibreProd {K V W : T.Etale} (hV : Etale.IsCoveredBy K V) (hW : Etale.IsCoveredBy K W)
    (hK : Etale.IsCoveredBy K (Etale.fibreProd K K)) : Etale.IsCoveredBy K (Etale.fibreProd V W) := fun z ↦ by
  obtain ⟨s, k₁, hk₁⟩ := hV ((Etale.fibreFst V W).left z)
  obtain ⟨t, k₂, hk₂⟩ := hW ((Etale.fibreSnd V W).left z)
  obtain ⟨Z₁, p₁, q₁, z₁, h₁, -, hz₁⟩ := Etale.exists_fibreProd_of_left_eq s (Etale.fibreFst V W) k₁ z hk₁
  obtain ⟨Z₂, p₂, q₂, z₂, h₂, -, hz₂⟩ := Etale.exists_fibreProd_of_left_eq t (q₁ ≫ Etale.fibreSnd V W) k₂ z₁ (by
    rw [hk₂, ← hz₁]
    exact (Scheme.Hom.comp_apply q₁.left (Etale.fibreSnd V W).left z₁).symm)
  let l : Z₂ ⟶ Etale.fibreProd K K := Etale.prodLift (q₂ ≫ p₁) p₂
  let st : Etale.fibreProd K K ⟶ Etale.fibreProd V W := Etale.prodLift (Etale.fibreFst K K ≫ s) (Etale.fibreSnd K K ≫ t)
  have hl : l ≫ st = q₂ ≫ q₁ := by
    refine Etale.prod_hom_ext ?_ ?_
    · rw [Category.assoc, Etale.prodLift_fst, ← Category.assoc, Etale.prodLift_fst, Category.assoc, h₁, Category.assoc]
    · rw [Category.assoc, Etale.prodLift_snd, ← Category.assoc, Etale.prodLift_snd, h₂, Category.assoc]
  obtain ⟨r, k, hk⟩ := hK (l.left z₂)
  refine ⟨r ≫ st, k, (Scheme.Hom.comp_apply r.left st.left k).trans ?_⟩
  rw [hk]
  refine (Scheme.Hom.comp_apply l.left st.left z₂).symm.trans ?_
  have h₃ : l.left ≫ st.left = q₂.left ≫ q₁.left := congrArg (fun r : Z₂ ⟶ _ ↦ r.left) hl
  rw [h₃, Scheme.Hom.comp_apply, hz₂, hz₁]

/-- A covering of a scheme over `T` gives a covering of its base change. -/
lemma Etale.IsCoveredBy.pullback_mem {K V : T.Etale} (h : Etale.IsCoveredBy K V) (m : T' ⟶ T) :
    Sieve.generate (Presieve.ofArrows (fun _ : K ⟶ V ↦ (Etale.pullback m).obj K) fun s ↦ (Etale.pullback m).map s) ∈
      T'.smallEtaleTopology ((Etale.pullback m).obj V) := by
  refine (mem_smallEtaleTopology_iff _ _).2 fun v ↦ ?_
  obtain ⟨s, k, hk⟩ := h (Limits.pullback.fst V.hom m v)
  obtain ⟨Z, b, l, ⟨z, hz⟩, hl⟩ := exists_etale_lift_of_left_eq (𝟙 ((Etale.pullback m).obj V)) s v k hk
  exact ⟨Z, b, z, ⟨_, l, _, Presieve.ofArrows.mk s, hl.trans (Category.comp_id b)⟩, hz⟩

namespace SectionMap

section Sets

variable {m : T' ⟶ T} {A : T.Etaleᵒᵖ ⥤ Type w} {A' : T'.Etaleᵒᵖ ⥤ Type w} (Θ : SectionMap m A A')
  (hA : Presieve.IsSheaf T.smallEtaleTopology A) (hA' : Presieve.IsSheaf T'.smallEtaleTopology A') {K V : T.Etale}

include hA in
/-- Sections over a scheme covered by `K` are known by their inverse images, if this is so for sections over `K`. -/
lemma injective_family_of_isCoveredBy (hK : Function.Injective (Θ.family K)) (hV : Etale.IsCoveredBy K V) :
    Function.Injective (Θ.family V) := fun x y h ↦ by
  refine (hA _ hV.mem).isSeparatedFor.ext ?_
  rintro W f ⟨_, g, _, ⟨s⟩, rfl⟩
  have h₁ : A.map s.op x = A.map s.op y := hK (by rw [← Θ.family_naturality, ← Θ.family_naturality, h])
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h₁]

include hA hA' in
/-- If the sections over `K` do not change, then the sections over a scheme covered by `K` do not change. -/
theorem bijective_family_of_isCoveredBy (hK : Function.Bijective (Θ.family K)) (hV : Etale.IsCoveredBy K V)
    (hKV : ∀ s t : K ⟶ V, Etale.IsCoveredBy K (Etale.fibreOver s t)) : Function.Bijective (Θ.family V) := by
  refine ⟨Θ.injective_family_of_isCoveredBy hA hK.1 hV, fun x' ↦ ?_⟩
  choose a ha using fun s : K ⟶ V ↦ hK.2 (A'.map ((Etale.pullback m).map s).op x')
  have hcomp : Presieve.Arrows.Compatible A (fun s : K ⟶ V ↦ s) a := by
    intro s t W f g hfg
    have h₁ : A.map (Etale.fibreOverFst s t).op (a s) = A.map (Etale.fibreOverSnd s t).op (a t) := by
      refine Θ.injective_family_of_isCoveredBy hA hK.1 (hKV s t) ?_
      rw [← Θ.family_naturality, ← Θ.family_naturality, ha, ha, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
        ← op_comp, ← Functor.map_comp, ← Functor.map_comp, Etale.fibreOver_condition]
    have h₂ := congrArg (A.map (Etale.fibreOverLift f g hfg).op) h₁
    rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Etale.fibreOverLift_fst,
      Etale.fibreOverLift_snd] at h₂
  obtain ⟨x, hx, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 ((Presieve.isSheafFor_iff_generate _).2 (hA _ hV.mem)) a hcomp
  refine ⟨x, (hA' _ (hV.pullback_mem m)).isSeparatedFor.ext ?_⟩
  rintro W f ⟨_, g, _, ⟨s⟩, rfl⟩
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, Θ.family_naturality, hx, ha]

end Sets

section Torsors

variable {m : T' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)} (h : Φ.IsGroupMap)

/-- The image of the difference of two sections of a torsor. -/
lemma family_diff {P : Torsor T.smallEtaleTopology G} {P' : Torsor T'.smallEtaleTopology G'} {Θ : SectionMap m P.obj P'.obj}
    (hΘ : Φ.IsEquivariant Θ) {W : T.Etale} (x y : P.obj.obj (op W)) :
    (show G'.obj (op ((Etale.pullback m).obj W)) from Φ.family W (P.diff x y)) = P'.diff (Θ.family W x) (Θ.family W y) := by
  refine (P'.diff_eq_iff.2 ?_).symm
  refine (hΘ (V := (Etale.pullback m).obj W) (Limits.pullback.fst W.hom m) Limits.pullback.condition (P.diff x y) x).symm.trans ?_
  exact congrArg (Θ.family W) (P.diff_smul x y)

include h in
lemma family_mul {W : T.Etale} (g g' : G.obj (op W)) :
    (show G'.obj (op ((Etale.pullback m).obj W)) from Φ.family W (show G.obj (op W) from g * g')) =
      (show G'.obj (op ((Etale.pullback m).obj W)) from Φ.family W g) *
        (show G'.obj (op ((Etale.pullback m).obj W)) from Φ.family W g') :=
  h _ _ g g'

variable (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
  (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat)) (H : Φ.IsInverseImage) {K : T.Etale}
  (hK : Surjective K.hom)

include hK in
/-- A surjective étale map covers the final object. -/
lemma coversTop_of_surjective : T.smallEtaleTopology.CoversTop (fun _ : PUnit.{1} ↦ K) := by
  refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ _ (Etale.isTerminalTop T) _).2
    ((mem_smallEtaleTopology_iff _ _).2 fun x ↦ ?_)
  obtain ⟨y, hy⟩ := hK.surj x
  have h₁ : ((Etale.isTerminalTop T).from K).left = K.hom :=
    (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Etale.isTerminalTop T).from K))
  exact ⟨K, (Etale.isTerminalTop T).from K, y, ⟨PUnit.unit, ⟨𝟙 K⟩⟩, (congr($h₁ y)).trans hy⟩

/-- Two torsors with sections over a covering `K` are isomorphic if the differences of the sections on `K × K` agree. -/
lemma nonempty_iso_of_diff_eq (hKT : T.smallEtaleTopology.CoversTop (fun _ : PUnit.{1} ↦ K)) {P Q : Torsor T.smallEtaleTopology G}
    (x : P.obj.obj (op K)) (y : Q.obj.obj (op K))
    (hd : ∀ ⦃W : T.Etale⦄ (a b : W ⟶ K), P.diff (P.obj.map b.op x) (P.obj.map a.op x) = Q.diff (Q.obj.map b.op y) (Q.obj.map a.op y)) :
    Nonempty (P ≅ Q) := by
  refine Torsor.nonempty_iso_of_isCohomologous (P := P) (fun _ : PUnit.{1} ↦ x) hKT (fun _ ↦ y) ⟨1, fun i j W a b ↦ ?_⟩
  rw [Torsor.cocycle_ev, Torsor.cocycle_ev, hd]
  simp

include hK in
lemma surjective_pullback_hom (m : T' ⟶ T) : Surjective ((Etale.pullback m).obj K).hom :=
  MorphismProperty.pullback_snd (P := @Surjective) K.hom m hK

include H h hG hG' hK in
/-- A torsor with a section over `K' = K ×_T T'` comes from a torsor with a section over `K`, if the sections of the group over `K × K`
do not change and those over `K × K × K` are known by their images. -/
theorem exists_torsor_of_section (hK₂ : Function.Bijective (Φ.family (Etale.fibreProd K K)))
    (hK₃ : Function.Injective (Φ.family (Etale.fibreProd (Etale.fibreProd K K) K))) (P' : Torsor T'.smallEtaleTopology G')
    (x' : P'.obj.obj (op ((Etale.pullback m).obj K))) :
    ∃ (P : Torsor T.smallEtaleTopology G) (Θ : SectionMap m P.obj P'.obj), Φ.IsEquivariant Θ ∧ Nonempty (P.obj.obj (op K)) := by
  -- the cocycle
  let K₂ := Etale.fibreProd K K
  let p₁ : K₂ ⟶ K := Etale.fibreFst K K
  let p₂ : K₂ ⟶ K := Etale.fibreSnd K K
  obtain ⟨c, hc⟩ := hK₂.2 (show G'.obj (op ((Etale.pullback m).obj K₂)) from P'.diff (P'.obj.map ((Etale.pullback m).map p₂).op x')
    (P'.obj.map ((Etale.pullback m).map p₁).op x'))
  let c₀ : G.obj (op K₂) := c
  have hmap {W : T.Etale} (a b : W ⟶ K) :
      (show G'.obj (op ((Etale.pullback m).obj W)) from Φ.family W (show G.obj (op W) from G.map (Etale.prodLift a b).op c₀)) =
        P'.diff (P'.obj.map ((Etale.pullback m).map b).op x') (P'.obj.map ((Etale.pullback m).map a).op x') := by
    have e₁ := Φ.family_naturality (Etale.prodLift a b) c
    refine e₁.symm.trans ((congrArg (G'.map ((Etale.pullback m).map (Etale.prodLift a b)).op) hc).trans ?_)
    rw [P'.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← Functor.map_comp, ← Functor.map_comp,
      Etale.prodLift_fst, Etale.prodLift_snd]
  have htrans₀ {a b d : Etale.fibreProd K₂ K ⟶ K} :
      G.map (Etale.prodLift a b).op c₀ * G.map (Etale.prodLift b d).op c₀ = G.map (Etale.prodLift a d).op c₀ := by
    refine hK₃ ((family_mul h _ _).trans ?_)
    have e₁ := hmap a b
    have e₂ := hmap b d
    have e₃ := hmap a d
    refine ((congrArg₂ (· * ·) e₁ e₂).trans ?_).trans e₃.symm
    exact P'.diff_mul_diff _ _ _
  let γ : PresheafOfGroups.OneCocycle G (fun _ : PUnit.{1} ↦ K) :=
    { ev := fun _ _ W a b ↦ G.map (Etale.prodLift a b).op c₀
      ev_precomp := fun _ _ W' W φ a b ↦ by
        rw [← Functor.map_comp_apply, ← op_comp]
        refine congrArg (fun r : W' ⟶ K₂ ↦ G.map r.op c₀) (Etale.prod_hom_ext ?_ ?_)
        · rw [Category.assoc, Etale.prodLift_fst, Etale.prodLift_fst]
        · rw [Category.assoc, Etale.prodLift_snd, Etale.prodLift_snd]
      ev_trans := fun _ _ _ W a b d ↦ by
        let l : W ⟶ Etale.fibreProd K₂ K := Etale.prodLift (Etale.prodLift a b) d
        let q₁ : Etale.fibreProd K₂ K ⟶ K := Etale.fibreFst K₂ K ≫ p₁
        let q₂ : Etale.fibreProd K₂ K ⟶ K := Etale.fibreFst K₂ K ≫ p₂
        let q₃ : Etale.fibreProd K₂ K ⟶ K := Etale.fibreSnd K₂ K
        have hl₁ : l ≫ q₁ = a := by rw [← Category.assoc, Etale.prodLift_fst, Etale.prodLift_fst]
        have hl₂ : l ≫ q₂ = b := by rw [← Category.assoc, Etale.prodLift_fst, Etale.prodLift_snd]
        have hl₃ : l ≫ q₃ = d := Etale.prodLift_snd _ _
        have key {x y : Etale.fibreProd K₂ K ⟶ K} {x' y' : W ⟶ K} (hx : l ≫ x = x') (hy : l ≫ y = y') :
            G.map (Etale.prodLift x' y').op c₀ = G.map l.op (G.map (Etale.prodLift x y).op c₀) := by
          rw [← Functor.map_comp_apply, ← op_comp]
          refine congrArg (fun r : W ⟶ K₂ ↦ G.map r.op c₀) (Etale.prod_hom_ext ?_ ?_)
          · rw [Category.assoc, Etale.prodLift_fst, Etale.prodLift_fst, hx]
          · rw [Category.assoc, Etale.prodLift_snd, Etale.prodLift_snd, hy]
        rw [key hl₁ hl₂, key hl₂ hl₃, key hl₁ hl₃, ← map_mul, htrans₀] }
  have hKT := coversTop_of_surjective hK
  let P := γ.torsor hG hKT
  let e : P.obj.obj (op K) := γ.torsorSection hG hKT PUnit.unit
  obtain ⟨P'', Θ, hΘ⟩ := exists_torsor hG hG' H h P
  -- the inverse image has the same cocycle as `P'`
  have hd {W : T.Etale} (a b : W ⟶ K) : P''.diff (P''.obj.map ((Etale.pullback m).map b).op (Θ.family K e))
      (P''.obj.map ((Etale.pullback m).map a).op (Θ.family K e)) =
        P'.diff (P'.obj.map ((Etale.pullback m).map b).op x') (P'.obj.map ((Etale.pullback m).map a).op x') := by
    refine Eq.trans ?_ (hmap a b)
    rw [Θ.family_naturality, Θ.family_naturality, ← family_diff hΘ]
    exact congrArg (Φ.family W) (γ.torsor_cocycle_ev hG hKT PUnit.unit PUnit.unit a b)
  obtain ⟨i⟩ := nonempty_iso_of_diff_eq (coversTop_of_surjective (surjective_pullback_hom hK m)) (Θ.family K e) x' fun W a b ↦ by
    let l : W ⟶ (Etale.pullback m).obj K₂ := Etale.liftFibreProd a b
    have hl₁ : l ≫ (Etale.pullback m).map p₁ = a := Etale.liftFibreProd_fst _ _
    have hl₂ : l ≫ (Etale.pullback m).map p₂ = b := Etale.liftFibreProd_snd _ _
    have e₁ := congrArg (G'.map l.op) (hd p₁ p₂)
    rw [P''.map_diff, P'.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp, hl₁, hl₂] at e₁
    exact e₁
  exact ⟨P, postcomp Θ i.hom.hom, hΘ.postcomp i.hom, ⟨e⟩⟩

include hK in
/-- Two torsors with sections over `K` and the same inverse image are isomorphic, if the sections of the group over `K` do not change
and those over `K × K` are known by their images. -/
theorem nonempty_iso_of_sections (hK₁ : Function.Surjective (Φ.family K)) (hK₂ : Function.Injective (Φ.family (Etale.fibreProd K K)))
    {P Q : Torsor T.smallEtaleTopology G} (x : P.obj.obj (op K)) (y : Q.obj.obj (op K)) {P' : Torsor T'.smallEtaleTopology G'}
    {Θ : SectionMap m P.obj P'.obj} (hΘ : Φ.IsEquivariant Θ) {Θ₁ : SectionMap m Q.obj P'.obj} (hΘ₁ : Φ.IsEquivariant Θ₁) :
    Nonempty (P ≅ Q) := by
  obtain ⟨g, hg⟩ := hK₁ (show G'.obj (op ((Etale.pullback m).obj K)) from P'.diff (Θ₁.family K y) (Θ.family K x))
  let g₀ : G.obj (op K) := g
  let y₁ : Q.obj.obj (op K) := g₀ • y
  have hy₁ : Θ₁.family K y₁ = Θ.family K x := by
    refine (hΘ₁ (V := (Etale.pullback m).obj K) (Limits.pullback.fst K.hom m) Limits.pullback.condition g₀ y).trans ?_
    refine (congrArg (· • Θ₁.family K y) (show Φ.gapp (V := (Etale.pullback m).obj K) (Limits.pullback.fst K.hom m)
      Limits.pullback.condition g₀ = P'.diff (Θ₁.family K y) (Θ.family K x) from hg)).trans ?_
    exact P'.diff_smul _ _
  refine nonempty_iso_of_diff_eq (coversTop_of_surjective hK) x y₁ fun W a b ↦ ?_
  let l : W ⟶ Etale.fibreProd K K := Etale.prodLift a b
  have hl₁ : l ≫ Etale.fibreFst K K = a := Etale.prodLift_fst _ _
  have hl₂ : l ≫ Etale.fibreSnd K K = b := Etale.prodLift_snd _ _
  have e₁ : P.diff (P.obj.map (Etale.fibreSnd K K).op x) (P.obj.map (Etale.fibreFst K K).op x) =
      Q.diff (Q.obj.map (Etale.fibreSnd K K).op y₁) (Q.obj.map (Etale.fibreFst K K).op y₁) := by
    refine hK₂ ?_
    have e₂ := family_diff hΘ (P.obj.map (Etale.fibreSnd K K).op x) (P.obj.map (Etale.fibreFst K K).op x)
    have e₃ := family_diff hΘ₁ (Q.obj.map (Etale.fibreSnd K K).op y₁) (Q.obj.map (Etale.fibreFst K K).op y₁)
    rw [← Θ.family_naturality, ← Θ.family_naturality] at e₂
    rw [← Θ₁.family_naturality, ← Θ₁.family_naturality, hy₁] at e₃
    exact e₂.trans e₃.symm
  have e₂ := congrArg (G.map l.op) e₁
  rw [P.map_diff, Q.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
    ← Functor.map_comp_apply, ← op_comp, ← op_comp, hl₁, hl₂] at e₂
  exact e₂

end Torsors

end SectionMap

end AlgebraicGeometry.Scheme
