/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocallyConstantFunctions

/-!
# The torsor of numberings of a locally constant sheaf

Let `F` be a sheaf of sets on the étale site of `X`, and `K` a finite set. A numbering of `F` by `K`, over `M` étale over
`X`, is a family of sections `s_k ∈ F(M)`, `k ∈ K`, which makes `F` constant with value `K` over `M` (`IsFrame`). The
numberings form a sheaf of sets. The group of permutations of `K` acts on it, and the action is simply transitive. If `F`
is locally isomorphic to the constant sheaf `K`, this sheaf is a torsor under the constant sheaf of groups `Perm(K)`
(`frameTorsor`). It is trivial over `M` if and only if `F` has a numbering over `M`.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology (Type u)) {K : Type u}

/-- Two sections of a sheaf which are equal near each point are equal. -/
theorem section_ext_of_local {M : X.Etale} {x y : F.obj.obj (op M)}
    (h : ∀ m : M.left, ∃ (V : X.Etale) (a : V ⟶ M), m ∈ Set.range a.left ∧ F.obj.map a.op x = F.obj.map a.op y) :
    x = y := by
  let R : Sieve M :=
    { arrows V a := F.obj.map a.op x = F.obj.map a.op y
      downward_closed := fun {_ _ a} ha b ↦ by rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha] }
  have hR : R ∈ X.smallEtaleTopology M := (mem_smallEtaleTopology_iff _ _).2 fun m ↦ by
    obtain ⟨V, a, ⟨v, hv⟩, hy⟩ := h m
    exact ⟨V, a, v, hy, hv⟩
  exact (((isSheaf_iff_isSheaf_of_type _ _).1 F.property) R hR).isSeparatedFor.ext fun V a ha ↦ ha

/-- The points near which a locally constant function is constant. -/
theorem exists_etale_of_isLocallyConstant {M : X.Etale} {h : M.left → K} (hh : IsLocallyConstant h) (m : M.left) :
    ∃ (V : X.Etale) (a : V ⟶ M), m ∈ Set.range a.left ∧ ∀ v, h (a.left v) = h m := by
  obtain ⟨O, hO, hmO, hOc⟩ := (IsLocallyConstant.iff_exists_open _).1 hh m
  let O' : M.left.Opens := ⟨O, hO⟩
  have hM : Etale M.hom := M.prop
  exact ⟨Etale.mk (O'.ι ≫ M.hom), MorphismProperty.Over.homMk O'.ι rfl, ⟨⟨m, hmO⟩, rfl⟩,
    fun v : ↥(O' : Scheme.{u}) ↦ hOc _ v.2⟩

/-- A locally constant choice among sections `s_k` defines a section. -/
theorem exists_select {M : X.Etale} {h : M.left → K} (hh : IsLocallyConstant h) (s : K → F.obj.obj (op M)) :
    ∃ y : F.obj.obj (op M), ∀ (V : X.Etale) (a : V ⟶ M) (k : K), (∀ v, h (a.left v) = k) →
      F.obj.map a.op y = F.obj.map a.op (s k) := by
  let R : Sieve M :=
    { arrows V a := ∃ k, ∀ v, h (a.left v) = k
      downward_closed := by
        rintro V V' a ⟨k, hk⟩ b
        exact ⟨k, fun v ↦ (congrArg h (Scheme.Hom.comp_apply b.left a.left v)).trans (hk _)⟩ }
  have hR : R ∈ X.smallEtaleTopology M := (mem_smallEtaleTopology_iff _ _).2 fun m ↦ by
    obtain ⟨V, a, ⟨v, hv⟩, ha⟩ := exists_etale_of_isLocallyConstant hh m
    exact ⟨V, a, v, ⟨h m, ha⟩, hv⟩
  choose k hk using fun (V : X.Etale) (a : V ⟶ M) (ha : R a) ↦ (show ∃ k, ∀ v, h (a.left v) = k from ha)
  -- two constants on the same `V` give the same section
  have key {V : X.Etale} (a : V ⟶ M) (k₁ k₂ : K) (h₁ : ∀ v, h (a.left v) = k₁) (h₂ : ∀ v, h (a.left v) = k₂) :
      F.obj.map a.op (s k₁) = F.obj.map a.op (s k₂) := by
    refine section_ext_of_local F fun v ↦ ⟨V, 𝟙 V, ⟨v, rfl⟩, ?_⟩
    rw [(h₁ v).symm.trans (h₂ v)]
  let fam : Presieve.FamilyOfElements F.obj R.arrows := fun V a ha ↦ F.obj.map a.op (s (k V a ha))
  have hfam : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    change F.obj.map g₁.op (F.obj.map f₁.op _) = F.obj.map g₂.op (F.obj.map f₂.op _)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← w]
    refine key (g₁ ≫ f₁) _ _ (fun v ↦ ?_) (fun v ↦ ?_)
    · exact (congrArg h (Scheme.Hom.comp_apply g₁.left f₁.left v)).trans (hk _ f₁ h₁ _)
    · rw [w]
      exact (congrArg h (Scheme.Hom.comp_apply g₂.left f₂.left v)).trans (hk _ f₂ h₂ _)
  obtain ⟨y, hy, -⟩ := ((isSheaf_iff_isSheaf_of_type _ _).1 F.property) R hR fam hfam
  refine ⟨y, fun V a k' hk' ↦ ?_⟩
  have ha : R a := ⟨k', hk'⟩
  exact (hy a ha).trans (key a _ _ (hk V a ha) hk')

/-- The section which is `s_k` where the locally constant function `h` is `k`. -/
def selectSection {M : X.Etale} {h : M.left → K} (hh : IsLocallyConstant h) (s : K → F.obj.obj (op M)) :
    F.obj.obj (op M) := (exists_select F hh s).choose

theorem selectSection_map {M : X.Etale} {h : M.left → K} (hh : IsLocallyConstant h) (s : K → F.obj.obj (op M))
    {V : X.Etale} (a : V ⟶ M) (k : K) (hk : ∀ v, h (a.left v) = k) :
    F.obj.map a.op (selectSection F hh s) = F.obj.map a.op (s k) :=
  (exists_select F hh s).choose_spec V a k hk

/-- `selectSection` is known near each point. -/
theorem exists_selectSection_map {M : X.Etale} {h : M.left → K} (hh : IsLocallyConstant h) (s : K → F.obj.obj (op M))
    (m : M.left) : ∃ (V : X.Etale) (a : V ⟶ M), m ∈ Set.range a.left ∧ (∀ v, h (a.left v) = h m) ∧
      F.obj.map a.op (selectSection F hh s) = F.obj.map a.op (s (h m)) := by
  obtain ⟨V, a, hm, ha⟩ := exists_etale_of_isLocallyConstant hh m
  exact ⟨V, a, hm, ha, selectSection_map F hh s a _ ha⟩

/-- The family of sections `s_k ∈ F(M)` is a numbering of `F` by `K` over `M`: the `s_k` are different at each point, and
every section of `F` is, near each point, one of the `s_k`. -/
structure IsFrame {M : X.Etale} (s : K → F.obj.obj (op M)) : Prop where
  eq_of_map_eq {V : X.Etale} (a : V ⟶ M) (_ : V.left) {i j : K} (h : F.obj.map a.op (s i) = F.obj.map a.op (s j)) : i = j
  exists_local {V : X.Etale} (a : V ⟶ M) (x : F.obj.obj (op V)) (v : V.left) :
    ∃ (V' : X.Etale) (b : V' ⟶ V) (i : K), v ∈ Set.range b.left ∧ F.obj.map b.op x = F.obj.map (b ≫ a).op (s i)

variable {F}

theorem IsFrame.map {M M' : X.Etale} {s : K → F.obj.obj (op M)} (h : IsFrame F s) (c : M' ⟶ M) :
    IsFrame F (fun i ↦ F.obj.map c.op (s i)) where
  eq_of_map_eq a v i j hij := by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp] at hij
    exact h.eq_of_map_eq (a ≫ c) v hij
  exists_local a x v := by
    obtain ⟨V', b, i, hv, hb⟩ := h.exists_local (a ≫ c) x v
    refine ⟨V', b, i, hv, hb.trans ?_⟩
    rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]

/-- A numbering of a constant sheaf. -/
theorem ConstantValue.isFrame (κ : ConstantValue F K) (M : X.Etale) : IsFrame F (κ.γ M) where
  eq_of_map_eq a v i j h := by
    rw [κ.map_γ, κ.map_γ] at h
    exact κ.γ_injective _ v h
  exists_local a x v := by
    obtain ⟨V', b, e, hv, hb⟩ := κ.exists_local _ x v
    exact ⟨V', b, e, hv, hb.trans (κ.map_γ _ _).symm⟩

/-- To be a numbering is a local condition. -/
theorem isFrame_of_local {M : X.Etale} {s : K → F.obj.obj (op M)}
    (h : ∀ m : M.left, ∃ (V : X.Etale) (a : V ⟶ M), m ∈ Set.range a.left ∧ IsFrame F (fun i ↦ F.obj.map a.op (s i))) :
    IsFrame F s where
  eq_of_map_eq {V} a v i j hij := by
    obtain ⟨V₁, a₁, ⟨v₁, hv₁⟩, h₁⟩ := h (a.left v)
    obtain ⟨Z, p, q, z, hpq, -, -⟩ := Etale.exists_fibreProd_of_left_eq a a₁ v v₁ hv₁.symm
    refine h₁.eq_of_map_eq q z ?_
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← hpq, op_comp, Functor.map_comp_apply,
      Functor.map_comp_apply, hij]
  exists_local {V} a x v := by
    obtain ⟨V₁, a₁, ⟨v₁, hv₁⟩, h₁⟩ := h (a.left v)
    obtain ⟨Z, p, q, z, hpq, hp, -⟩ := Etale.exists_fibreProd_of_left_eq a a₁ v v₁ hv₁.symm
    obtain ⟨V', b, i, ⟨v', hv'⟩, hb⟩ := h₁.exists_local q (F.obj.map p.op x) z
    refine ⟨V', b ≫ p, i, ⟨v', (Scheme.Hom.comp_apply b.left p.left v').trans ((congrArg _ hv').trans hp)⟩, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hb, ← Functor.map_comp_apply, ← op_comp, Category.assoc, Category.assoc, hpq]

/-- Near each point, a permuted numbering. -/
theorem isFrame_selectSection [Finite K] {M : X.Etale} {s : K → F.obj.obj (op M)} (hs : IsFrame F s)
    (g : LocallyConstant M.left (Equiv.Perm K)) :
    IsFrame F (fun i ↦ selectSection F (h := fun m ↦ (g m)⁻¹ i)
      (g.isLocallyConstant.comp fun σ : Equiv.Perm K ↦ σ⁻¹ i) s) := by
  refine isFrame_of_local fun m ↦ ?_
  obtain ⟨V, a, hm, ha₀⟩ := exists_etale_of_isLocallyConstant g.isLocallyConstant m
  have ha : ∀ v, g (a.left v) = g m := ha₀
  refine ⟨V, a, hm, ?_⟩
  have h₁ (i : K) : F.obj.map a.op (selectSection F (h := fun m ↦ (g m)⁻¹ i)
      (g.isLocallyConstant.comp fun σ : Equiv.Perm K ↦ σ⁻¹ i) s) = F.obj.map a.op (s ((g m)⁻¹ i)) :=
    selectSection_map F _ s a _ fun v ↦ by rw [ha v]
  simp only [h₁]
  have h₂ := hs.map a
  exact ⟨fun b v i j hij ↦ (g m)⁻¹.injective (h₂.eq_of_map_eq b v hij), fun b x v ↦ by
    obtain ⟨V', c, i, hv, hc⟩ := h₂.exists_local b x v
    refine ⟨V', c, g m i, hv, hc.trans ?_⟩
    exact congrArg (fun k ↦ F.obj.map (c ≫ b).op (F.obj.map a.op (s k))) ((g m).symm_apply_apply i).symm⟩

/-- Two numberings differ by a locally constant permutation. -/
theorem IsFrame.exists_perm [Finite K] {M : X.Etale} {s t : K → F.obj.obj (op M)} (hs : IsFrame F s) (ht : IsFrame F t) :
    ∃ g : LocallyConstant M.left (Equiv.Perm K), ∀ m : M.left, ∃ (V : X.Etale) (a : V ⟶ M), m ∈ Set.range a.left ∧
      (∀ v, g (a.left v) = g m) ∧ ∀ i, F.obj.map a.op (t i) = F.obj.map a.op (s ((g m)⁻¹ i)) := by
  classical
  -- a common neighbourhood for all indices
  have h₁ (m : M.left) : ∃ (σ : Equiv.Perm K) (V : X.Etale) (a : V ⟶ M), m ∈ Set.range a.left ∧
      ∀ i, F.obj.map a.op (t i) = F.obj.map a.op (s (σ⁻¹ i)) := by
    have h₂ (T : Finset K) : ∃ (φ : K → K) (V : X.Etale) (a : V ⟶ M), m ∈ Set.range a.left ∧
        ∀ i ∈ T, F.obj.map a.op (t i) = F.obj.map a.op (s (φ i)) := by
      induction T using Finset.induction_on with
      | empty => exact ⟨id, M, 𝟙 M, ⟨m, rfl⟩, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
      | insert j T hj ih =>
        obtain ⟨φ, V, a, ⟨v, hv⟩, ha⟩ := ih
        obtain ⟨V', b, k, ⟨v', hv'⟩, hb⟩ := hs.exists_local a (F.obj.map a.op (t j)) v
        refine ⟨Function.update φ j k, V', b ≫ a,
          ⟨v', (Scheme.Hom.comp_apply b.left a.left v').trans ((congrArg _ hv').trans hv)⟩, fun i hi ↦ ?_⟩
        rcases eq_or_ne i j with rfl | hij
        · have e : F.obj.map (b ≫ a).op (t i) = F.obj.map b.op (F.obj.map a.op (t i)) := by
            rw [op_comp, Functor.map_comp_apply]
          rw [e, hb, Function.update_self]
        · rw [Function.update_of_ne hij, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
            ha i (Finset.mem_of_mem_insert_of_ne hi hij)]
    have := Fintype.ofFinite K
    obtain ⟨φ, V, a, ⟨v, hv⟩, ha⟩ := h₂ Finset.univ
    have hφ : Function.Injective φ := fun i j hij ↦ ht.eq_of_map_eq a v (by
      rw [ha i (Finset.mem_univ i), ha j (Finset.mem_univ j), hij])
    refine ⟨(Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφ))⁻¹, V, a, ⟨v, hv⟩, fun i ↦ ?_⟩
    rw [inv_inv]
    exact ha i (Finset.mem_univ i)
  choose g V a hm ha using h₁
  -- the permutation is unique at each point
  have huniq (m : M.left) (v : (V m).left) : g ((a m).left v) = g m := by
    obtain ⟨v₁, hv₁⟩ := hm ((a m).left v)
    obtain ⟨Z, p, q, z, hpq, -, -⟩ := Etale.exists_fibreProd_of_left_eq (a m) (a ((a m).left v)) v v₁ hv₁.symm
    have h₂ (i : K) : (g ((a m).left v))⁻¹ i = (g m)⁻¹ i := by
      refine hs.eq_of_map_eq (p ≫ a m) z ?_
      have e₁ : F.obj.map (p ≫ a m).op (t i) = F.obj.map (p ≫ a m).op (s ((g m)⁻¹ i)) := by
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha m i]
      have e₂ : F.obj.map (p ≫ a m).op (t i) = F.obj.map (p ≫ a m).op (s ((g ((a m).left v))⁻¹ i)) := by
        rw [hpq, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha _ i]
      exact e₂.symm.trans e₁
    exact inv_injective (Equiv.ext h₂)
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_exists_open]
    intro m
    have hae : Etale (a m).left := by
      have hU : Etale M.hom := M.prop
      have hV : Etale (V m).hom := (V m).prop
      have h₁ : Etale ((a m).left ≫ M.hom) := by rw [MorphismProperty.Over.w (a m)]; exact hV
      exact Etale.of_comp (a m).left M.hom
    refine ⟨Set.range (a m).left, (a m).left.isOpenMap.isOpen_range, hm m, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact huniq m v
  exact ⟨⟨g, hg⟩, fun m ↦ ⟨V m, a m, hm m, huniq m, ha m⟩⟩

variable (F K) in
/-- The presheaf of the numberings of `F` by `K`. -/
def framePresheaf : X.Etaleᵒᵖ ⥤ Type u where
  obj M := { s : K → F.obj.obj M // IsFrame F (M := M.unop) s }
  map {_ _} c := ↾fun s ↦ ⟨fun i ↦ F.obj.map c (s.1 i), s.2.map c.unop⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (funext fun i ↦ Functor.map_id_apply F.obj _ (s.1 i))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (funext fun i ↦ Functor.map_comp_apply F.obj f g (s.1 i))

variable (F K) in
theorem isSheaf_framePresheaf : Presieve.IsSheaf X.smallEtaleTopology (framePresheaf F K) := by
  intro M R hR fam hfam
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1 F.property
  let famᵢ (i : K) : Presieve.FamilyOfElements F.obj R.arrows := fun V a ha ↦ (fam a ha).1 i
  have hfamᵢ (i : K) : (famᵢ i).Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
    congrFun (congrArg Subtype.val (hfam g₁ g₂ h₁ h₂ w)) i
  choose s hs _ using fun i ↦ hF R hR (famᵢ i) (hfamᵢ i)
  have hfr : IsFrame F s := isFrame_of_local fun m ↦ by
    obtain ⟨V, a, v, ha, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 hR m
    refine ⟨V, a, ⟨v, hv⟩, ?_⟩
    have h₁ : (fun i ↦ F.obj.map a.op (s i)) = (fam a ha).1 := funext fun i ↦ hs i a ha
    rw [h₁]
    exact (fam a ha).2
  refine ⟨⟨s, hfr⟩, fun V a ha ↦ Subtype.ext (funext fun i ↦ hs i a ha), fun t ht ↦ ?_⟩
  refine Subtype.ext (funext fun i ↦ ?_)
  exact ((hF R hR).isSeparatedFor _ _ _ (fun V a ha ↦ congrFun (congrArg Subtype.val (ht a ha)) i)
    (fun V a ha ↦ hs i a ha))

/-- The action of a locally constant permutation on a numbering. -/
def permFrame [Finite K] {M : X.Etale} (g : LocallyConstant M.left (Equiv.Perm K))
    (s : (framePresheaf F K).obj (op M)) : (framePresheaf F K).obj (op M) :=
  ⟨fun i ↦ selectSection F (h := fun m ↦ (g m)⁻¹ i) (g.isLocallyConstant.comp fun σ : Equiv.Perm K ↦ σ⁻¹ i) s.1,
    isFrame_selectSection s.2 g⟩

theorem permFrame_map [Finite K] {M : X.Etale} (g : LocallyConstant M.left (Equiv.Perm K))
    (s : (framePresheaf F K).obj (op M)) {V : X.Etale} (a : V ⟶ M) (σ : Equiv.Perm K)
    (hσ : ∀ v, g (a.left v) = σ) (i : K) :
    F.obj.map a.op ((permFrame g s).1 i) = F.obj.map a.op (s.1 (σ⁻¹ i)) :=
  selectSection_map F (h := fun m ↦ (g m)⁻¹ i) (g.isLocallyConstant.comp fun σ : Equiv.Perm K ↦ σ⁻¹ i) s.1 a
    (σ⁻¹ i) fun v ↦ congrArg (fun τ : Equiv.Perm K ↦ τ⁻¹ i) (hσ v)

/-- `permFrame g s` is determined by its restrictions to the places where `g` is constant. -/
theorem permFrame_eq_of_local [Finite K] {M : X.Etale} (g : LocallyConstant M.left (Equiv.Perm K))
    (s t : (framePresheaf F K).obj (op M))
    (h : ∀ m : M.left, ∃ (V : X.Etale) (a : V ⟶ M), m ∈ Set.range a.left ∧ (∀ v, g (a.left v) = g m) ∧
      ∀ i, F.obj.map a.op (t.1 i) = F.obj.map a.op (s.1 ((g m)⁻¹ i))) : permFrame g s = t := by
  refine Subtype.ext (funext fun i ↦ section_ext_of_local F fun m ↦ ?_)
  obtain ⟨V, a, hm, hg, ha⟩ := h m
  exact ⟨V, a, hm, (permFrame_map g s a (g m) hg i).trans (ha i).symm⟩

variable (F K) in
/-- The torsor of the numberings of `F` by `K`, if `F` has a numbering near each point: a torsor under the constant sheaf
of groups `Perm(K)`. -/
def frameTorsor [Finite K]
    (h : ∀ x : X, ∃ (V : X.Etale) (v : V.left), V.hom v = x ∧ Nonempty ((framePresheaf F K).obj (op V))) :
    Torsor X.smallEtaleTopology (locConstGroup X (Equiv.Perm K)) where
  obj := framePresheaf F K
  isSheaf := isSheaf_framePresheaf F K
  smul M g s := permFrame (M := M.unop) g s
  one_smul M s := permFrame_eq_of_local (M := M.unop) _ s s fun m ↦
    ⟨M.unop, 𝟙 _, ⟨m, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul_smul M g g' s := by
    let g₁ : LocallyConstant M.unop.left (Equiv.Perm K) := g
    let g₂ : LocallyConstant M.unop.left (Equiv.Perm K) := g'
    refine permFrame_eq_of_local (M := M.unop) (g₁ * g₂) s _ fun m ↦ ?_
    obtain ⟨V, a, ⟨v, hv⟩, ha⟩ := exists_etale_of_isLocallyConstant
      (g₁.isLocallyConstant.prodMk g₂.isLocallyConstant) m
    have ha₁ (v) : g₁ (a.left v) = g₁ m := congrArg Prod.fst (ha v)
    have ha₂ (v) : g₂ (a.left v) = g₂ m := congrArg Prod.snd (ha v)
    refine ⟨V, a, ⟨v, hv⟩, fun v ↦ congrArg₂ (· * ·) (ha₁ v) (ha₂ v), fun i ↦ ?_⟩
    refine (permFrame_map g₁ _ a (g₁ m) ha₁ i).trans ((permFrame_map g₂ s a (g₂ m) ha₂ _).trans ?_)
    have e : (g₂ m)⁻¹ ((g₁ m)⁻¹ i) = ((g₁ * g₂) m)⁻¹ i := by
      rw [LocallyConstant.mul_apply, mul_inv_rev, Equiv.Perm.mul_apply]
    rw [e]
  map_smul {M M'} c g s := by
    let g₁ : LocallyConstant M.unop.left (Equiv.Perm K) := g
    refine (permFrame_eq_of_local (M := M'.unop) _ _ _ fun m ↦ ?_).symm
    obtain ⟨V, a, hm, ha⟩ := exists_etale_of_isLocallyConstant
      (g₁.isLocallyConstant.comp_continuous c.unop.left.continuous) m
    refine ⟨V, a, hm, ha, fun i ↦ ?_⟩
    have h₁ := permFrame_map g₁ s (a ≫ c.unop) (g₁ (c.unop.left m)) (fun v ↦
      (congrArg g₁ (Scheme.Hom.comp_apply a.left c.unop.left v)).trans (ha v)) i
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply] at h₁
    exact h₁
  existsUnique_smul M s t := by
    obtain ⟨g, hg⟩ := s.2.exists_perm t.2
    refine ⟨g, permFrame_eq_of_local (M := M.unop) g s t hg, fun g' hg' ↦ ?_⟩
    let g₁ : LocallyConstant M.unop.left (Equiv.Perm K) := g'
    refine LocallyConstant.ext fun m ↦ inv_injective (Equiv.ext fun i ↦ ?_)
    obtain ⟨V, a, ⟨v, hv⟩, -, ha⟩ := hg m
    obtain ⟨V', b, ⟨v', hv'⟩, hb⟩ := exists_etale_of_isLocallyConstant g₁.isLocallyConstant m
    obtain ⟨Z, p, q, z, hpq, -, -⟩ := Etale.exists_fibreProd_of_left_eq a b v v' (hv.trans hv'.symm)
    refine (s.2.eq_of_map_eq (p ≫ a) z ?_).symm
    have h₁ : permFrame g₁ s = t := hg'
    have e₁ : F.obj.map (p ≫ a).op (t.1 i) = F.obj.map (p ≫ a).op (s.1 ((g m)⁻¹ i)) := by
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg _ (ha i)
    have e₂ : F.obj.map (p ≫ a).op (t.1 i) = F.obj.map (p ≫ a).op (s.1 ((g₁ m)⁻¹ i)) := by
      rw [← h₁, hpq]
      exact permFrame_map g₁ s (q ≫ b) (g₁ m) (fun w ↦
        (congrArg g₁ (Scheme.Hom.comp_apply q.left b.left w)).trans (hb (q.left w))) i
    exact e₁.symm.trans e₂
  locallyNonempty M := by
    let R : Sieve M :=
      { arrows V _ := Nonempty ((framePresheaf F K).obj (op V))
        downward_closed := fun ⟨s⟩ b ↦ ⟨(framePresheaf F K).map b.op s⟩ }
    refine ⟨R, (mem_smallEtaleTopology_iff _ _).2 fun m ↦ ?_, fun _ _ h ↦ h⟩
    obtain ⟨V, v, hv, ⟨s⟩⟩ := h (M.hom m)
    let c : M ⟶ Etale.top X := (Etale.isTerminalTop X).from M
    let d : V ⟶ Etale.top X := (Etale.isTerminalTop X).from V
    have hc : c.left = M.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    have hd : d.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w d)
    obtain ⟨Z, p, q, z, -, hp, -⟩ := Etale.exists_fibreProd_of_left_eq c d m v (by rw [hc, hd]; exact hv.symm)
    exact ⟨Z, p, z, ⟨(framePresheaf F K).map q.op s⟩, hp⟩

end AlgebraicGeometry.Scheme
