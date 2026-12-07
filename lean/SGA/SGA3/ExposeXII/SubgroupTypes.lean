/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupConjugation
import SGA.SGA3.ExposeXI.SubgroupCharts

/-!
# SGA 3, Exposé XII, preliminaries: the type of a subgroup of multiplicative type

Let `G` be a group scheme over `S`, and `K` a subgroup of multiplicative type of `G_T`. (Subgroups are subgroup functors, see `SubgroupSections`.)

* `HasTypeAt K t M`: the subgroup `K` is of type `M` at the point `t` of `T`: over some field-valued point at `t`, it is the image of a monomorphism from
  `D(M)`.
* `IsMultSubgroup.exists_hasTypeAt`, `HasTypeAt.unique`: the type exists and is unique.
* `isClopen_hasTypeAt`: it is locally constant.
* `hasTypeAt_res_iff`: it is stable under base change.
* `hasTypeAt_image_iff`: for the image of a group `H` of multiplicative type, it is the type of `H` (IX 1.4).
* `eq_of_le_of_hasTypeAt`: if `K ≤ K'` and the two subgroups have the same types, then `K = K'`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S} {M M' : Type u} [CommGroup M] [CommGroup M']

section Order

/-- Subgroup functors are ordered by inclusion. -/
instance : PartialOrder (SubgroupSections G T) where
  le K K' := ∀ ⦃Z : Over S⦄ (f : Z ⟶ T), K.carrier f ≤ K'.carrier f
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h h' Z f := (h f).trans (h' f)
  le_antisymm _ _ h h' := SubgroupSections.ext_mem fun _ f _ ↦ ⟨fun hx ↦ h f hx, fun hx ↦ h' f hx⟩

lemma le_def {K K' : SubgroupSections G T} : K ≤ K' ↔ ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ G.X), x ∈ K.carrier f → x ∈ K'.carrier f :=
  ⟨fun h _ f _ hx ↦ h f hx, fun h _ f _ hx ↦ h f _ hx⟩

lemma res_mono {K K' : SubgroupSections G T} (h : K ≤ K') (g : T' ⟶ T) : K.res g ≤ K'.res g := fun _ f ↦ h (f ≫ g)

lemma conjSubgroup_mono {K K' : SubgroupSections G T} (h : K ≤ K') (g : T ⟶ G.X) : conjSubgroup g K ≤ conjSubgroup g K' :=
  fun _ f ↦ Subgroup.comap_mono (h f)

lemma conjSubgroup_le_iff {K K' : SubgroupSections G T} (g : T ⟶ G.X) : conjSubgroup g K ≤ conjSubgroup g K' ↔ K ≤ K' := by
  refine ⟨fun h ↦ ?_, fun h ↦ conjSubgroup_mono h g⟩
  have h1 := conjSubgroup_mono h g⁻¹
  rwa [← conjSubgroup_mul, ← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one, conjSubgroup_one] at h1

end Order

section Field

variable {k : Type u} [Field k] {q : Spec (.of k) ⟶ S}

/-- A monomorphism `D(v) : D(M) ⟶ D(M')` over a nonempty scheme: the homomorphism `v` is surjective. -/
lemma surjective_of_isMonoSections [Nonempty T.left] {v : M' →* M}
    (h : IsMonoSections (constSections (Grp.ofHom (diagonalizableMap S v)) T)) : Function.Surjective v := by
  let p : M →* M ⧸ v.range := QuotientGroup.mk' v.range
  have h1 : constSections (Grp.ofHom (diagonalizableMap S p)) T = constSections (Grp.ofHom (diagonalizableMap S (1 : M →* M ⧸ v.range))) T := by
    refine compSections_injective h (HomSections.ext_app fun Z f (x : Z ⟶ diagonalizableGroup S (M ⧸ v.range)) ↦ ?_)
    change (x ≫ diagonalizableMap S p) ≫ diagonalizableMap S v = (x ≫ diagonalizableMap S (1 : M →* M ⧸ v.range)) ≫ diagonalizableMap S v
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap,
      diagonalizableGroupPoints_diagonalizableMap]
    refine MonoidHom.ext fun a ↦ ?_
    change diagonalizableGroupPoints Z x (p (v a)) = diagonalizableGroupPoints Z x 1
    have h2 : p (v a) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    rw [h2]
  have h3 := eq_of_constSections_diagonalizable h1
  intro m
  have h4 : p m = 1 := DFunLike.congr_fun h3 m
  exact (QuotientGroup.eq_one_iff _).mp h4

/-- Over a field, let the image of a monomorphism `φ : D(M) ⟶ G` be contained in the image of a monomorphism `φ' : D(M') ⟶ G`, with `M'` finitely
generated. Then `φ = φ' ∘ D(v)` for a surjective homomorphism `v : M' → M`. -/
lemma exists_surjective_of_le [Group.FG M'] {φ : HomSections (Grp.mk (diagonalizableGroup S M)) G (Over.mk q)}
    {φ' : HomSections (Grp.mk (diagonalizableGroup S M')) G (Over.mk q)} (hφ : IsMonoSections φ) (hφ' : IsMonoSections φ')
    (h : imageSections φ ≤ imageSections φ') :
    ∃ v : M' →* M, Function.Surjective v ∧ compSections φ' (constSections (Grp.ofHom (diagonalizableMap S v)) (Over.mk q)) = φ := by
  obtain ⟨θ, hθ⟩ := exists_factor_sections hφ' φ fun Z f y ↦ h f ⟨y, rfl⟩
  obtain ⟨v, rfl⟩ := exists_eq_diagonalizable_of_field q θ
  have hne : Nonempty (Over.mk q).left := ⟨closedPoint k⟩
  refine ⟨v, surjective_of_isMonoSections (T := Over.mk q) fun Z f x y hxy ↦ hφ f ?_, hθ⟩
  rw [← hθ]
  exact congrArg (φ'.app f) hxy

/-- Over a field, if two monomorphisms from `D(M)` and `D(M')` have the same image, the groups `M` and `M'` are isomorphic. -/
lemma nonempty_mulEquiv_of_imageSections_eq [Group.FG M] [Group.FG M'] {φ : HomSections (Grp.mk (diagonalizableGroup S M)) G (Over.mk q)}
    {φ' : HomSections (Grp.mk (diagonalizableGroup S M')) G (Over.mk q)} (hφ : IsMonoSections φ) (hφ' : IsMonoSections φ')
    (h : imageSections φ = imageSections φ') : Nonempty (M ≃* M') := by
  obtain ⟨v, hv, e⟩ := exists_surjective_of_le hφ hφ' h.le
  obtain ⟨w, hw, e'⟩ := exists_surjective_of_le hφ' hφ h.ge
  have hne : Nonempty (Over.mk q).left := ⟨closedPoint k⟩
  have h1 : v.comp w = MonoidHom.id M := by
    refine eq_of_constSections_diagonalizable (S := S) (T := Over.mk q) (compSections_injective hφ (HomSections.ext_app fun Z f x ↦ ?_))
    have e1 := congrArg (fun χ : HomSections (Grp.mk (diagonalizableGroup S M)) G (Over.mk q) ↦ χ.app f x) e
    have e2 := congrArg (fun χ : HomSections (Grp.mk (diagonalizableGroup S M')) G (Over.mk q) ↦ χ.app f (x ≫ diagonalizableMap S v)) e'
    change φ.app f (x ≫ diagonalizableMap S (v.comp w)) = φ.app f (x ≫ diagonalizableMap S (MonoidHom.id M))
    have e3 : x ≫ diagonalizableMap S (v.comp w) = (x ≫ diagonalizableMap S v) ≫ diagonalizableMap S w := by
      refine (diagonalizableGroupPoints Z).injective ?_
      rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap,
        MonoidHom.comp_assoc]
    have e4 : x ≫ diagonalizableMap S (MonoidHom.id M) = x := by
      refine (diagonalizableGroupPoints Z).injective ?_
      rw [diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_id]
    rw [e3, e4]
    exact e2.trans e1
  exact ⟨(MulEquiv.ofBijective w ⟨fun a b hab ↦ by
    have := congrArg v hab
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, h1] at this
    exact this, hw⟩)⟩

end Field

section Types

/-- The subgroup `K` of `G_T` is of type `M` at the point `t` of `T`: over some field-valued point at `t`, it is the image of a monomorphism from
`D(M)`. -/
def HasTypeAt (K : SubgroupSections G T) (t : T.left) (M : Type u) [CommGroup M] : Prop :=
  ∃ (k : Type u) (_ : Field k) (q : Spec (.of k) ⟶ S) (c : Over.mk q ⟶ T) (φ : HomSections (Grp.mk (diagonalizableGroup S M)) G (Over.mk q)),
    c.left (closedPoint k) = t ∧ IsMonoSections φ ∧ K.res c = imageSections φ

/-- A subgroup of multiplicative type has a type at every point. -/
theorem _root_.SGA.SGA3.ExposeXI.IsMultSubgroup.exists_hasTypeAt {K : SubgroupSections G T} (hK : IsMultSubgroup K) (t : T.left) :
    ∃ (M : Type u) (_ : CommGroup M) (_ : Group.FG M), HasTypeAt K t M := by
  obtain ⟨V, f, v, M, _, hfg, φ, -, hv, hφ, hKφ⟩ := hK.exists_etale t
  refine ⟨M, inferInstance, hfg, V.left.residueField v, inferInstance, V.left.fromSpecResidueField v ≫ V.hom, residuePoint v ≫ f, φ.res (residuePoint v),
    ?_, hφ.res _, ?_⟩
  · change f.left (V.left.fromSpecResidueField v (closedPoint _)) = t
    rw [← hv]
    exact congrArg f.left (V.left.fromSpecResidueField_apply v _)
  · rw [SubgroupSections.res_comp, hKφ, res_imageSections]

/-- If `K` is the image of a monomorphism from `D(M)` over a nonempty scheme over `T`, it is of type `M` at the points below. -/
lemma hasTypeAt_of_imageSections {K : SubgroupSections G T} (f : T' ⟶ T) {φ : HomSections (Grp.mk (diagonalizableGroup S M)) G T'}
    (hφ : IsMonoSections φ) (h : K.res f = imageSections φ) (t' : T'.left) : HasTypeAt K (f.left t') M := by
  refine ⟨T'.left.residueField t', inferInstance, T'.left.fromSpecResidueField t' ≫ T'.hom, residuePoint t' ≫ f, φ.res (residuePoint t'),
    ?_, hφ.res _, ?_⟩
  · exact congrArg f.left (T'.left.fromSpecResidueField_apply t' _)
  · rw [SubgroupSections.res_comp, h, res_imageSections]

/-- The type at a point is unique. -/
theorem HasTypeAt.unique [Group.FG M] [Group.FG M'] {K : SubgroupSections G T} {t : T.left} (h : HasTypeAt K t M) (h' : HasTypeAt K t M') :
    Nonempty (M ≃* M') := by
  obtain ⟨k, _, q, c, φ, hc, hφ, e⟩ := h
  obtain ⟨k', _, q', c', φ', hc', hφ', e'⟩ := h'
  obtain ⟨l, _, r, d, d', hdd, -, -⟩ := exists_common_point c c' (closedPoint k) (closedPoint k') (hc.trans hc'.symm)
  refine nonempty_mulEquiv_of_imageSections_eq (hφ.res d) (hφ'.res d') ?_
  rw [← res_imageSections, ← res_imageSections, ← e, ← e', ← SubgroupSections.res_comp, ← SubgroupSections.res_comp, hdd]

lemma HasTypeAt.of_mulEquiv {K : SubgroupSections G T} {t : T.left} (h : HasTypeAt K t M) (e : M ≃* M') : HasTypeAt K t M' := by
  obtain ⟨k, _, q, c, φ, hc, hφ, hK⟩ := h
  let i := diagonalizableGroupIsoOfMulEquiv S e
  have hmi : Mono i.inv.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).inv)
  exact ⟨k, inferInstance, q, c, precompSections i.inv φ, hc, hφ.precomp i.inv, hK.trans (imageSections_precomp_iso φ i.symm).symm⟩

/-- The type of the restriction of a subgroup. -/
theorem hasTypeAt_res_iff {K : SubgroupSections G T} (g : T' ⟶ T) (t' : T'.left) : HasTypeAt (K.res g) t' M ↔ HasTypeAt K (g.left t') M := by
  constructor
  · rintro ⟨k, _, q, c, φ, rfl, hφ, e⟩
    exact ⟨k, inferInstance, q, c ≫ g, φ, rfl, hφ, (SubgroupSections.res_comp _ _ _).trans e⟩
  · rintro ⟨k, _, q, c, φ, hc, hφ, e⟩
    obtain ⟨l, _, r, d, d', hdd, hd, hd'⟩ := exists_common_point c g (closedPoint k) t' hc
    refine ⟨l, inferInstance, r, d', φ.res d, hd', hφ.res d, ?_⟩
    rw [← SubgroupSections.res_comp, ← hdd, SubgroupSections.res_comp, e, res_imageSections]

/-- A subgroup of multiplicative type which is of type `M` at `t` is of type `M` near `t`. -/
theorem HasTypeAt.exists_opens [Group.FG M] {K : SubgroupSections G T} (hK : IsMultSubgroup K) {t : T.left} (h : HasTypeAt K t M) :
    ∃ U : T.left.Opens, t ∈ U ∧ ∀ t' ∈ U, HasTypeAt K t' M := by
  obtain ⟨V, f, v, M₁, _, _, φ, hf, hv, hφ, e⟩ := hK.exists_etale t
  have h1 : HasTypeAt K t M₁ := by
    rw [← hv]
    exact hasTypeAt_of_imageSections f hφ e v
  obtain ⟨ε⟩ := h1.unique h
  refine ⟨⟨Set.range f.left, f.left.isOpenMap.isOpen_range⟩, ⟨v, hv⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact (hasTypeAt_of_imageSections f hφ e w).of_mulEquiv ε

/-- The type of a subgroup of multiplicative type is locally constant (IX 1.4.1). -/
theorem isClopen_hasTypeAt [Group.FG M] {K : SubgroupSections G T} (hK : IsMultSubgroup K) : IsClopen {t : T.left | HasTypeAt K t M} := by
  refine ⟨⟨isOpen_iff_forall_mem_open.mpr fun t ht ↦ ?_⟩, isOpen_iff_forall_mem_open.mpr fun t ht ↦ ?_⟩
  · obtain ⟨M₁, _, _, h₁⟩ := hK.exists_hasTypeAt t
    obtain ⟨U, hU, h⟩ := h₁.exists_opens hK
    refine ⟨U, fun t' ht' h' ↦ ht ?_, U.isOpen, hU⟩
    obtain ⟨ε⟩ := (h t' ht').unique h'
    exact h₁.of_mulEquiv ε
  · obtain ⟨U, hU, h⟩ := HasTypeAt.exists_opens hK ht
    exact ⟨U, h, U.isOpen, hU⟩

/-- The type of a conjugate subgroup. -/
lemma HasTypeAt.conj {K : SubgroupSections G T} {t : T.left} (h : HasTypeAt K t M) (g : T ⟶ G.X) : HasTypeAt (conjSubgroup g K) t M := by
  obtain ⟨k, _, q, c, φ, hc, hφ, e⟩ := h
  exact ⟨k, inferInstance, q, c, conjSections (c ≫ g) φ, hc, hφ.conj _, by rw [res_conjSubgroup, e, conjSubgroup_imageSections]⟩

/-- The image of a group `H` of multiplicative type is of type `M` at `t` iff `H` is. -/
theorem hasTypeAt_image_iff [Group.FG M] {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType H.X.hom] [Mono h.hom.hom] (t : T.left) : HasTypeAt (SubgroupSections.image h) t M ↔ HasType H t M := by
  have key {N : Type u} [CommGroup N] (hN : HasType H t N) : HasTypeAt (SubgroupSections.image h) t N := by
    obtain ⟨k, _, x, ⟨a, ha⟩, ⟨e⟩⟩ := hN
    have ha' : a = closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    subst ha'
    let X : Over S := Over.mk (x ≫ T.hom)
    let D : Grp (Over S) := Grp.mk (diagonalizableGroup S N)
    let i : (GroupScheme.baseChange X.hom).obj D ≅ (GroupScheme.baseChange x).obj H := baseChangeDiagonalizableGroupIso X.hom ≪≫ e.symm
    let w : (GroupScheme.baseChange X.hom).obj D ⟶ (GroupScheme.baseChange X.hom).obj G := i.hom ≫ pullHom x h
    have hmp : Mono (pullHom x h).hom.hom := mono_pullHom x h
    have hmi : Mono i.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).hom)
    have hmw : Mono w.hom.hom := inferInstanceAs (Mono (i.hom.hom.hom ≫ (pullHom x h).hom.hom))
    refine ⟨k, inferInstance, x ≫ T.hom, Over.homMk x rfl, sectionsOfHom w, ha, isMonoSections_sectionsOfHom w, ?_⟩
    rw [← image_homOfSectionsOver, homOfSectionsOver_sectionsOfHom, image_comp_iso (T := X) i, image_pullHom]
  refine ⟨fun hM ↦ ?_, key⟩
  obtain ⟨N, _, hN⟩ := hH.exists_hasType t
  have : Group.FG N := hH.locallyOfFiniteType_iff.mp inferInstance t N hN
  obtain ⟨ε⟩ := (key hN).unique hM
  exact hN.of_mulEquiv ε

/-- Let `K ≤ K'` be subgroups of multiplicative type which have the same types at all points. Then `K = K'`. -/
theorem eq_of_le_of_hasTypeAt {K K' : SubgroupSections G T} (hK : IsMultSubgroup K) (hK' : IsMultSubgroup K') (hle : K ≤ K')
    (h : ∀ t : T.left, ∃ (M : Type u) (_ : CommGroup M) (_ : Group.FG M), HasTypeAt K t M ∧ HasTypeAt K' t M) : K = K' := by
  -- it is enough to compare the two over a covering by flat morphisms
  let R : Sieve T :=
    { arrows Z g := K.res g = K'.res g
      downward_closed {Z Z'} g hg k := by
        rw [SubgroupSections.res_comp, SubgroupSections.res_comp, hg] }
  refine hK.eq_of_sieve hK' (R := R) (mem_fpqc_of_flat R fun t ↦ ?_) fun T' k hk ↦ hk
  obtain ⟨V, f, v, N, _, _, φ, hf, hv, hφ, e⟩ := hK.exists_etale t
  obtain ⟨V', f', v', N', _, _, φ', hf', hv', hφ', e'⟩ := hK'.exists_etale t
  -- a common étale neighbourhood
  obtain ⟨p, hp, hp'⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := f'.left) v v' (hv.trans hv'.symm)
  let W : Over S := Over.mk (pullback.fst f.left f'.left ≫ V.hom)
  let a : W ⟶ V := Over.homMk (pullback.fst f.left f'.left) rfl
  let a' : W ⟶ V' := Over.homMk (pullback.snd f.left f'.left) (by
    change _ = pullback.fst f.left f'.left ≫ V.hom
    rw [← Over.w f, ← Over.w f', pullback.condition_assoc])
  have haa : a ≫ f = a' ≫ f' := Over.OverMorphism.ext pullback.condition
  have hflat : Flat f.left := inferInstance
  have hfp : LocallyOfFinitePresentation f.left := inferInstance
  have haf : Flat a.left := inferInstanceAs (Flat (pullback.fst f.left f'.left))
  have hafp : LocallyOfFinitePresentation a.left := inferInstanceAs (LocallyOfFinitePresentation (pullback.fst f.left f'.left))
  have hle' : imageSections (φ.res a) ≤ imageSections (φ'.res a') := by
    rw [← res_imageSections, ← res_imageSections, ← e, ← e', ← SubgroupSections.res_comp, ← SubgroupSections.res_comp, haa]
    exact res_mono hle _
  obtain ⟨θ, hθ⟩ := exists_factor_sections (hφ'.res a') (φ.res a) fun Z g y ↦ hle' g ⟨y, rfl⟩
  obtain ⟨O, w, hpO, hw⟩ := exists_opens_eq_diagonalizable θ p
  let O' : Over S := Over.mk (O.ι ≫ W.hom)
  have hne : Nonempty O'.left := ⟨⟨p, hpO⟩⟩
  have hfactor : compSections (φ'.res (openIncl O ≫ a')) (constSections (Grp.ofHom (diagonalizableMap S w)) O') = φ.res (openIncl O ≫ a) := by
    rw [← hw, SGA.SGA3.ExposeXI.res_comp a' (openIncl O), ← res_compSections, hθ, SGA.SGA3.ExposeXI.res_comp]
  have hwsurj : Function.Surjective w := surjective_of_isMonoSections (T := O') fun Z g x y hxy ↦ hφ.res (openIncl O ≫ a) g (by
    rw [← hfactor]
    exact congrArg ((φ'.res (openIncl O ≫ a')).app g) hxy)
  -- the groups of characters are isomorphic, so `w` is bijective
  have hN : HasTypeAt K t N := by
    rw [← hv]
    exact hasTypeAt_of_imageSections f hφ e v
  have hN' : HasTypeAt K' t N' := by
    rw [← hv']
    exact hasTypeAt_of_imageSections f' hφ' e' v'
  obtain ⟨M, _, _, hM, hM'⟩ := h t
  obtain ⟨ε⟩ := hN.unique hM
  obtain ⟨ε'⟩ := hM'.unique hN'
  have hbij : Function.Bijective w := by
    let w' : N' →* N' := (ε.trans ε').toMonoidHom.comp w
    have hw' : Function.Surjective w' := (ε.trans ε').surjective.comp hwsurj
    have : Module.Finite ℤ (Additive N') := Module.Finite.iff_addGroup_fg.mpr inferInstance
    have h1 := OrzechProperty.injective_of_surjective_endomorphism (R := ℤ) (M := Additive N') (MonoidHom.toAdditive w').toIntLinearMap hw'
    exact ⟨fun x y hxy ↦ h1 (congrArg (fun z ↦ (ε.trans ε') z) hxy), hwsurj⟩
  refine ⟨O', openIncl O ≫ a ≫ f, ⟨p, hpO⟩, ?_, ?_, ?_, ?_⟩
  · change f.left ((pullback.fst f.left f'.left) p) = t
    rw [hp, hv]
  · exact inferInstanceAs (Flat (O.ι ≫ a.left ≫ f.left))
  · exact inferInstanceAs (LocallyOfFinitePresentation (O.ι ≫ a.left ≫ f.left))
  · change K.res (openIncl O ≫ a ≫ f) = K'.res (openIncl O ≫ a ≫ f)
    have e1 : K.res (openIncl O ≫ a ≫ f) = imageSections (φ.res (openIncl O ≫ a)) := by
      rw [← Category.assoc, SubgroupSections.res_comp, e, res_imageSections]
    have e2 : K'.res (openIncl O ≫ a ≫ f) = imageSections (φ'.res (openIncl O ≫ a')) := by
      rw [haa, ← Category.assoc, SubgroupSections.res_comp, e', res_imageSections]
    rw [e1, e2, ← hfactor]
    let i := MulEquiv.ofBijective w hbij
    refine le_antisymm (fun Z g x ⟨y, hy⟩ ↦ ⟨_, hy⟩) fun Z g x ⟨y, hy⟩ ↦ ⟨y ≫ diagonalizableMap S i.symm.toMonoidHom, ?_⟩
    rw [← hy]
    change (φ'.res (openIncl O ≫ a')).app g ((y ≫ diagonalizableMap S i.symm.toMonoidHom) ≫ diagonalizableMap S w) = _
    congr 1
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc]
    have e3 : i.symm.toMonoidHom.comp w = MonoidHom.id N' := MonoidHom.ext fun a ↦ i.symm_apply_apply a
    rw [e3, MonoidHom.comp_id]

end Types

end SGA.SGA3.ExposeXII
