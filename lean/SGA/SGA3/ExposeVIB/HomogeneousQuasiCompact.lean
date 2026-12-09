/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.NeutralSaturation
import SGA.SGA3.ExposeVIB.IdentityComponent
import SGA.SGA3.ExposeVIB.Separation

/-!
# SGA 3, Exposé VI_B, 5.4 (ii): homogeneous spaces with a quasi-compact open meeting every fibre

* `exists_smul_eq_of_neutralSet_subset`: VI_A 2.6.4 over any field `k`, in the form used for 5.4
  (ii): if `X` is connected, every point of `X` is `g v` with `g` in a given set containing `G⁰` and
  `v` in a given nonempty open set. By base change to an algebraic closure, where it is
  `ExposeVIA.mem_neutralSaturation_iff`, and the components of `X_{k̄}` map onto `X`.
* `compactSpace_of_preconnected_fibres`: **5.4 (ii)** over a quasi-compact quasi-separated base:
  if the fibres of `X` are connected and an open `V`, quasi-compact over `S`, meets every nonempty
  fibre, then `X` is quasi-compact. As in SGA: a quasi-compact open `U ⊃ G⁰` (3.5) gives a
  surjection `U ×_S V → X` (`exists_smul_eq_of_neutralLocus_subset`, fibre by fibre).

* `quasiCompact_of_preconnected_fibres`: **5.4 (ii)** over any base: over each affine open `W` of
  `S`, a compact open over `W` contains the points of `G⁰` over `W`
  (`exists_isCompact_neutralLocus_inter_subset`, 3.5 for `G_W`), and `U ×_W (V ∩ X_W) → X_W` is
  surjective.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

variable {k : Type u} [Field k] {G X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left]

omit [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]
  [Surjective (ModObj.leftSMul G X).left] in
/-- The action is `fst • snd`. -/
lemma fst_smul_snd : fst G X • snd G X = γ[G, X] := by
  rw [CategoryTheory.Hom.smul_def, lift_fst_snd, Category.id_comp]

/-- VI_A 2.6.4, over any field, in the form used in VI_B 5.4 (ii): let `X` be connected, `V` a
nonempty open subset of `X` and `U` a subset of `G` containing `G⁰`. Every point of `X` is `g v`
with `g ∈ U` and `v ∈ V`. By base change to an algebraic closure, where it is
`mem_neutralSaturation_iff`. -/
theorem exists_smul_eq_of_neutralSet_subset [PreconnectedSpace X.left] {U : Set G.left}
    {V : Set X.left} (hU : ExposeVIA.neutralSet G ⊆ U) (hV : IsOpen V) (hVne : V.Nonempty)
    (p : X.left) : ∃ q : (G ⊗ X).left, (fst G X).left q ∈ U ∧ (snd G X).left q ∈ V ∧
      (γ[G, X]).left q = p := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ := ExposeVIA.modObjPullback f G X
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  have hX : LocallyOfFiniteType ((Over.pullback f).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom f))
  have hf : Surjective f := ⟨fun _ ↦ ⟨Classical.arbitrary _,
    Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  obtain ⟨p', rfl⟩ := (pullback.fst X.hom f).surjective p
  -- the component of `p'` meets the preimage of `V`
  have hcc := ExposeVIA.image_connectedComponent_pullback_fst X K p'
  rw [PreconnectedSpace.connectedComponent_eq_univ (pullback.fst X.hom f p')] at hcc
  obtain ⟨v, hv⟩ := hVne
  obtain ⟨y, hy, hyv⟩ : v ∈ pullback.fst X.hom f '' connectedComponent p' := by
    change v ∈ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) ''
      connectedComponent p'
    rw [hcc]
    trivial
  have hmem := (ExposeVIA.mem_neutralSaturation_iff (G := (Over.pullback f).obj G)
    (X := (Over.pullback f).obj X) (hV.preimage (pullback.fst X.hom f).continuous) p').mpr
    ⟨y, hy, show pullback.fst X.hom f y ∈ V from hyv ▸ hv⟩
  obtain ⟨q', ⟨hq₁, hq₂⟩, hq₃⟩ := hmem
  refine ⟨ExposeVIA.pairFst f G X q', ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_fst, Scheme.Hom.comp_apply]
    apply hU
    have hsub : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have hid : pullback.fst G.hom f
        (identityPoint K (Grp.mk ((Over.pullback f).obj G))) = identityPoint k (Grp.mk G) := by
      change pullback.fst G.hom f ((η[(Over.pullback f).obj G] : 𝟙_ _ ⟶ _).left _) =
        (η[G] : 𝟙_ _ ⟶ G).left _
      rw [← Scheme.Hom.comp_apply, one_left_comp_fst G f, Scheme.Hom.comp_apply]
      exact congrArg _ (hsub.elim _ _)
    have := (pullback.fst G.hom f).continuous.image_connectedComponent_subset
      (identityPoint K (Grp.mk ((Over.pullback f).obj G)))
    rw [hid] at this
    exact this ⟨_, hq₁, rfl⟩
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_snd, Scheme.Hom.comp_apply]
    exact hq₂
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_smul, Scheme.Hom.comp_apply, ← hq₃,
      fst_smul_snd]

section Base

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

/-- A point of `X` over `s` comes from the fibre at `s`. -/
lemma exists_fibreFst_eq_of_hom_eq (X : Over S) {s : S} {v : X.left} (hv : X.hom v = s) :
    ∃ y : (fibre X s).left, fibreFst X s y = v := by
  obtain ⟨y, hy, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
    (f := X.hom) (g := S.fromSpecResidueField s) v (⊥ : PrimeSpectrum (S.residueField s))
    (by rw [S.fromSpecResidueField_apply]; exact hv)
  exact ⟨y, hy⟩

variable (G) in
/-- VI_B 5.4 (ii), the surjectivity: every point of `X` is `g v` with `g ∈ U` and `v ∈ V`, if `U`
contains `G⁰`, the fibres of `X` are connected and `V` is an open set meeting every nonempty
fibre. -/
theorem exists_smul_eq_of_neutralLocus_subset [LocallyOfFiniteType G.hom]
    [Surjective (ModObj.leftSMul G X).left] (hX : ∀ s, LocallyOfFiniteType (fibre X s).hom)
    (hc : ∀ s, PreconnectedSpace (fibre X s).left) {U : Set G.left} (hU : neutralLocus G ⊆ U)
    {V : Set X.left} (hVo : IsOpen V) (hV : ∀ x : X.left, ∃ v ∈ V, X.hom v = X.hom x)
    (x : X.left) : ∃ q : (G ⊗ X).left, (fst G X).left q ∈ U ∧ (snd G X).left q ∈ V ∧
      (γ[G, X]).left q = x := by
  set s := X.hom x
  let f := S.fromSpecResidueField s
  let _ := ExposeVIA.modObjPullback f G X
  have : LocallyOfFiniteType (fibre G s).hom := locallyOfFiniteType_fibre G s
  have : LocallyOfFiniteType (fibre X s).hom := hX s
  have : Surjective (ModObj.leftSMul (fibre G s) (fibre X s)).left :=
    ExposeVIA.surjective_leftSMul_pullback f G X
  have : PreconnectedSpace (fibre X s).left := hc s
  obtain ⟨xs, hxs⟩ := exists_fibreFst_eq_of_hom_eq X (rfl : X.hom x = s)
  obtain ⟨v, hv, hvs⟩ := hV x
  obtain ⟨vs, hvs'⟩ := exists_fibreFst_eq_of_hom_eq X hvs
  obtain ⟨q, hq₁, hq₂, hq₃⟩ := exists_smul_eq_of_neutralSet_subset (G := fibre G s)
    (X := fibre X s) (U := fibreFst G s ⁻¹' U) (V := fibreFst X s ⁻¹' V)
    (fun y hy ↦ hU ((fibreFst_mem_neutralLocus_iff G s y).mpr hy))
    (hVo.preimage (fibreFst X s).continuous) ⟨vs, by rw [Set.mem_preimage, hvs']; exact hv⟩ xs
  refine ⟨ExposeVIA.pairFst f G X q, ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_fst, Scheme.Hom.comp_apply]
    exact hq₁
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_snd, Scheme.Hom.comp_apply]
    exact hq₂
  · rw [← Scheme.Hom.comp_apply, ExposeVIA.pairFst_smul, Scheme.Hom.comp_apply, hq₃]
    exact hxs

variable (G) in
/-- **VI_B 5.4 (ii)**, over a quasi-compact quasi-separated base: let `G`, locally of finite type,
act on `X` with `(g, x) ↦ (g x, x)` surjective, the fibres of `X` locally of finite type and
connected. If an open `V` of `X`, quasi-compact over `S`, meets every nonempty fibre, then `X` is
quasi-compact. Take a quasi-compact open `U ⊃ G⁰` (3.5); `U ×_S V → X` is surjective (VI_A 2.6.4).
(Gabber's counterexample in SGA shows that `V` is needed.) -/
theorem compactSpace_of_preconnected_fibres [CompactSpace S] [QuasiSeparatedSpace S]
    [LocallyOfFiniteType G.hom] [Surjective (ModObj.leftSMul G X).left]
    (hX : ∀ s, LocallyOfFiniteType (fibre X s).hom) (hc : ∀ s, PreconnectedSpace (fibre X s).left)
    (V : X.left.Opens) [QuasiCompact (Scheme.Opens.ι V ≫ X.hom)]
    (hV : ∀ x : X.left, ∃ v ∈ V, X.hom v = X.hom x) : CompactSpace X.left := by
  obtain ⟨U, hUc, hU⟩ := exists_isCompact_neutralLocus_subset G
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  have : QuasiCompact ((Scheme.Opens.ι U) ≫ G.hom) :=
    (quasiCompact_iff_compactSpace _).mpr inferInstance
  have : CompactSpace ↥(pullback ((Scheme.Opens.ι U) ≫ G.hom) ((Scheme.Opens.ι V) ≫ X.hom)) :=
    (quasiCompact_iff_compactSpace (pullback.snd ((Scheme.Opens.ι U) ≫ G.hom)
      ((Scheme.Opens.ι V) ≫ X.hom) ≫ (Scheme.Opens.ι V) ≫ X.hom)).mp
      inferInstance
  let m : pullback ((Scheme.Opens.ι U) ≫ G.hom) ((Scheme.Opens.ι V) ≫ X.hom) ⟶
      pullback G.hom X.hom :=
    pullback.map _ _ _ _ (Scheme.Opens.ι U) (Scheme.Opens.ι V) (𝟙 S) (by simp) (by simp)
  have hm := Scheme.Pullback.range_map ((Scheme.Opens.ι U) ≫ G.hom) ((Scheme.Opens.ι V) ≫ X.hom)
    G.hom X.hom (Scheme.Opens.ι U) (Scheme.Opens.ι V) (𝟙 S) (by simp) (by simp)
  have hsurj : Function.Surjective (m ≫ (γ[G, X]).left) := by
    intro x
    obtain ⟨q, hq₁, hq₂, hq₃⟩ := exists_smul_eq_of_neutralLocus_subset G hX hc hU V.isOpen hV x
    have hq : q ∈ Set.range m := by
      rw [hm, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      exact ⟨hq₁, hq₂⟩
    obtain ⟨p, rfl⟩ := hq
    exact ⟨p, by rw [Scheme.Hom.comp_apply]; exact hq₃⟩
  refine ⟨?_⟩
  rw [← Set.range_eq_univ.mpr hsurj]
  exact isCompact_range (m ≫ (γ[G, X]).left).continuous

variable (G) in
/-- VI_B 3.5 over an affine open `W` of any base: a compact open subset of `G` contains the points
of `neutralLocus G` over `W`. Apply 3.5 to `G_W` and push forward along `G_W → G`. -/
lemma exists_isCompact_neutralLocus_inter_subset (W : S.Opens) (hW : IsAffineOpen W) :
    ∃ U : Set G.left, IsCompact U ∧ IsOpen U ∧ U ⊆ G.hom ⁻¹' W ∧
      neutralLocus G ∩ G.hom ⁻¹' W ⊆ U := by
  have : IsAffine W := hW
  obtain ⟨U', hU'c, hU'⟩ := exists_isCompact_neutralLocus_subset ((Over.pullback W.ι).obj G)
  refine ⟨pullback.fst G.hom W.ι '' (U' : Set ((Over.pullback W.ι).obj G).left),
    hU'c.image (pullback.fst G.hom W.ι).continuous,
    (pullback.fst G.hom W.ι).isOpenMap _ U'.isOpen, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact (pullback.snd G.hom W.ι y).2
  rintro x ⟨hx, hxW⟩
  have hr : x ∈ Set.range (pullback.fst G.hom W.ι) := by
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact hxW
  obtain ⟨y, rfl⟩ := hr
  refine ⟨y, hU' ?_, rfl⟩
  rw [neutralLocus_pullback]
  exact hx

variable (G) in
/-- **VI_B 5.4 (ii)**: let `G`, locally of finite type over `S`, act on `X` with
`(g, x) ↦ (g x, x)` surjective, the fibres of `X` locally of finite type and connected. If an open
`V` of `X`, quasi-compact over `S`, meets every nonempty fibre, then `X` is quasi-compact over `S`.
Over an affine open `W` of `S`: a compact open `U` over `W` contains the points of `G⁰` over `W`
(3.5), and `U ×_W (V ∩ X_W) → X_W` is surjective (VI_A 2.6.4). -/
theorem quasiCompact_of_preconnected_fibres [LocallyOfFiniteType G.hom]
    [Surjective (ModObj.leftSMul G X).left]
    (hX : ∀ s, LocallyOfFiniteType (fibre X s).hom) (hc : ∀ s, PreconnectedSpace (fibre X s).left)
    (V : X.left.Opens) [QuasiCompact (Scheme.Opens.ι V ≫ X.hom)]
    (hV : ∀ x : X.left, ∃ v ∈ V, X.hom v = X.hom x) : QuasiCompact X.hom := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro W hW
  have : IsAffine W := hW
  obtain ⟨U, hUc, hUo, hUW, hU⟩ := exists_isCompact_neutralLocus_inter_subset G W hW
  -- the part of `V` over `W`
  let V' : X.left.Opens := V ⊓ X.hom ⁻¹ᵁ W
  have hV'c : IsCompact (V' : Set X.left) := by
    have h1 := (Scheme.Opens.ι V ≫ X.hom).isCompact_preimage (U := W) hW.isCompact
    convert h1.image (Scheme.Opens.ι V).continuous using 1
    ext x
    constructor
    · rintro ⟨hxV, hxW⟩
      exact ⟨⟨x, hxV⟩, hxW, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
  let Uo : G.left.Opens := ⟨U, hUo⟩
  have : CompactSpace Uo := isCompact_iff_compactSpace.mp hUc
  have : CompactSpace V' := isCompact_iff_compactSpace.mp hV'c
  -- both factor through `W`
  have hUr : Set.range (Scheme.Opens.ι Uo ≫ G.hom) ⊆ Set.range (Scheme.Opens.ι W) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hUW y.2
  have hVr : Set.range (Scheme.Opens.ι V' ≫ X.hom) ⊆ Set.range (Scheme.Opens.ι W) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact y.2.2
  let a := IsOpenImmersion.lift (Scheme.Opens.ι W) _ hUr
  let b := IsOpenImmersion.lift (Scheme.Opens.ι W) _ hVr
  have ha : a ≫ Scheme.Opens.ι W = Scheme.Opens.ι Uo ≫ G.hom := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ Scheme.Opens.ι W = Scheme.Opens.ι V' ≫ X.hom := IsOpenImmersion.lift_fac _ _ _
  have : QuasiCompact a := (quasiCompact_iff_compactSpace a).mpr inferInstance
  have : CompactSpace ↥(pullback a b) :=
    (quasiCompact_iff_compactSpace (pullback.snd a b ≫ b)).mp inferInstance
  have hpb : IsPullback (pullback.fst a b) (pullback.snd a b) (a ≫ Scheme.Opens.ι W)
      (b ≫ Scheme.Opens.ι W) :=
    ⟨⟨by rw [pullback.condition_assoc]⟩, ⟨pullbackIsPullbackOfCompMono a b (Scheme.Opens.ι W)⟩⟩
  let m := pullback.map (a ≫ Scheme.Opens.ι W) (b ≫ Scheme.Opens.ι W) G.hom X.hom
    (Scheme.Opens.ι Uo) (Scheme.Opens.ι V') (𝟙 S) (by rw [Category.comp_id, ha])
    (by rw [Category.comp_id, hb])
  have hm := Scheme.Pullback.range_map (a ≫ Scheme.Opens.ι W) (b ≫ Scheme.Opens.ι W) G.hom X.hom
    (Scheme.Opens.ι Uo) (Scheme.Opens.ι V') (𝟙 S) (by rw [Category.comp_id, ha])
    (by rw [Category.comp_id, hb])
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι] at hm
  -- `X_W` is the image of `U ×_W V'`
  have himg : (X.hom ⁻¹ᵁ W : Set X.left) =
      Set.range (hpb.isoPullback.hom ≫ m ≫ (γ[G, X]).left) := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq₁, hq₂, hq₃⟩ := exists_smul_eq_of_neutralLocus_subset G hX hc
        (U := U ∪ G.hom ⁻¹' (W : Set S)ᶜ)
        (fun y hy ↦ by
          by_cases hyW : G.hom y ∈ W
          · exact Or.inl (hU ⟨hy, hyW⟩)
          · exact Or.inr hyW) V.isOpen hV x
      have e₀ : (G ⊗ X).hom q = X.hom x := by
        rw [← hq₃, ← Scheme.Hom.comp_apply, Over.w]
        rfl
      have e₁ : G.hom ((fst G X).left q) = X.hom x := by
        rw [← e₀, ← Scheme.Hom.comp_apply, Over.w]
      have e₂ : X.hom ((snd G X).left q) = X.hom x := by
        rw [← e₀, ← Scheme.Hom.comp_apply, Over.w]
      have hq : q ∈ Set.range m := by
        rw [hm]
        refine ⟨?_, hq₂, ?_⟩
        · rcases hq₁ with h | h
          · exact h
          · exact absurd (e₁ ▸ hx) h
        · exact (show X.hom ((snd G X).left q) ∈ W from e₂ ▸ hx)
      obtain ⟨p, rfl⟩ := hq
      refine ⟨hpb.isoPullback.inv p, ?_⟩
      simp only [Scheme.Hom.comp_apply]
      rw [← Scheme.Hom.comp_apply hpb.isoPullback.inv, Iso.inv_hom_id]
      exact hq₃
    · rintro ⟨p, rfl⟩
      set r := m (hpb.isoPullback.hom p)
      have hr : r ∈ Set.range m := ⟨_, rfl⟩
      rw [hm] at hr
      have e₀ : (γ[G, X]).left ≫ X.hom = (snd G X).left ≫ X.hom := by
        rw [Over.w, Over.w]
        rfl
      have e : X.hom ((γ[G, X]).left r) = X.hom ((snd G X).left r) := by
        have h := congrArg (fun f : (G ⊗ X).left ⟶ S ↦ f r) e₀
        simpa only [Scheme.Hom.comp_apply] using h
      change X.hom ((γ[G, X]).left r) ∈ W
      rw [e]
      exact hr.2.2
  rw [himg]
  exact isCompact_range (hpb.isoPullback.hom ≫ m ≫ (γ[G, X]).left).continuous

end Base

end SGA.SGA3.ExposeVIB
