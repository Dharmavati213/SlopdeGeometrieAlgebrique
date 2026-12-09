/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.AccessibleFunctors
import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import SGA.SGA4.ExposeI.StrictSubobjectsPreaccessible
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import Mathlib.CategoryTheory.Sites.Canonical

/-!
# SGA 4, Exposé I, 9.11 (second assertion) and 9.11.2: every object is accessible

* `exists_fac_of_effectiveEpiFamily`: SGA's argument. Let `(f_α : T_α → X)` be a strict epimorphic
  family with at most `π` members whose fibre products are `π`-preaccessible, and `u : X → colim Y`
  with every `u f_α` factoring through some `Y_i`. Choose one `Y_{i₀}` for all `α` (largeness of the
  index set), then one `Y_{i₁}` where the pairs agree on the fibre products (preaccessibility, and
  largeness again); the arrows `T_α → Y_{i₁}` then descend to `X`.
* `isAccessibleObject_of_effectiveEpiFamily`: 9.11.2. A `π`-preaccessible `X` with such families is
  `π`-accessible.

* `effectiveEpiFamily_factoringArrows`: the family of 9.11.2. The coprojections of `colim Y` form a
  strict epimorphic family; by c) its sieve covers for the canonical topology, so does its pullback
  along `u`, and composing with the covers of each object by objects of `C` (transitivity of the
  canonical topology: SGA's II 2.5) gives the arrows from objects of `C` to `X` whose composite with
  `u` factors through some `Y_i`.
* `exists_isAccessibleObject`: 9.11, second assertion, with c) in its first alternative (universal
  strict epimorphic families, as sieves covering for the canonical topology). Every object is
  preaccessible by the first assertion; a large `π` bounds the cardinals of `C/X`, of the
  preaccessibility of `X` and of the fibre products `T ×_X T'`.

Not done: the second alternative of c) (sums, and universal strict epimorphisms).
-/

universe w u

open CategoryTheory Limits Cardinal Opposite

namespace SGA.SGA4.ExposeI

variable {E : Type u} [Category.{w} E] {π : Cardinal.{w}}

/-- For a `π`-preaccessible object `W`: two arrows `W → Y_i` which agree in `colim Y` agree in some
`Y_k`, for `Y` indexed by an ordered set large compared to `π`. -/
theorem exists_map_eq_of_isPreaccessibleFor {W : E}
    (hW : IsPreaccessibleFor (coyoneda.obj (op W)) π) {I : Type w} [PartialOrder I]
    (hI : IsLargeComparedTo I π) (Y : I ⥤ E) [HasColimit Y] {i : I}
    (a b : W ⟶ Y.obj i) (h : a ≫ colimit.ι Y i = b ≫ colimit.ι Y i) :
    ∃ (k : I) (hik : i ≤ k), a ≫ Y.map (homOfLE hik) = b ≫ Y.map (homOfLE hik) := by
  have := hI.1.2
  have hmono := hW.2 I hI Y
  have hpost : ∀ (z : W ⟶ Y.obj i), colimit.post Y (coyoneda.obj (op W))
      (colimit.ι (Y ⋙ coyoneda.obj (op W)) i z) = z ≫ colimit.ι Y i := fun z ↦
    ConcreteCategory.congr_hom (colimit.ι_post Y (coyoneda.obj (op W)) i) z
  have hinj := (mono_iff_injective _).1 hmono
  have h' : colimit.ι (Y ⋙ coyoneda.obj (op W)) i a = colimit.ι (Y ⋙ coyoneda.obj (op W)) i b :=
    hinj (by rw [hpost, hpost, h])
  obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.colimit_eq_iff _).1 h'
  refine ⟨k, leOfHom f, ?_⟩
  have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  rw [show g = f from Subsingleton.elim _ _] at hfg
  rw [← hf]
  exact hfg

/-- **I.9.11.2**, the argument: let `(f_α : T_α → X)` be a strict epimorphic family with at most `π`
members, whose fibre products `T_α ×_X T_β` are `π`-preaccessible. Let `Y` be indexed by an ordered
set large compared to `π ≥ ℵ₀`, and `u : X → colim Y` such that each `u f_α` factors through some
`Y_i`. Then `u` factors through some `Y_i`. -/
theorem exists_fac_of_effectiveEpiFamily [HasPullbacks E] (hπ : ℵ₀ ≤ π) {I : Type w}
    [PartialOrder I] (hI : IsLargeComparedTo I π) (Y : I ⥤ E) [HasColimit Y] {X : E}
    (u : X ⟶ colimit Y) {J : Type w} (hJ : #J ≤ π) (T : J → E) (f : (α : J) → T α ⟶ X)
    [EffectiveEpiFamily T f]
    (hpre : ∀ α β, IsPreaccessibleFor (coyoneda.obj (op (pullback (f α) (f β)))) π)
    (hfac : ∀ α, ∃ (i : I) (v : T α ⟶ Y.obj i), v ≫ colimit.ι Y i = f α ≫ u) :
    ∃ (i : I) (u' : X ⟶ Y.obj i), u' ≫ colimit.ι Y i = u := by
  choose i v hv using hfac
  obtain ⟨i₀, hi₀⟩ := hI.2 (Set.range i) (mk_range_le.trans hJ)
  have hi₀' : ∀ α, i α ≤ i₀ := fun α ↦ hi₀ ⟨α, rfl⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ∀ α, T α ⟶ Y.obj i₀, ∀ α, v₀ α ≫ colimit.ι Y i₀ = f α ≫ u :=
    ⟨fun α ↦ v α ≫ Y.map (homOfLE (hi₀' α)), fun α ↦ by simp only [Category.assoc, colimit.w, hv]⟩
  -- the pairs
  have hpair : ∀ p : J × J, ∃ (k : I) (h : i₀ ≤ k),
      pullback.fst (f p.1) (f p.2) ≫ v₀ p.1 ≫ Y.map (homOfLE h) =
        pullback.snd (f p.1) (f p.2) ≫ v₀ p.2 ≫ Y.map (homOfLE h) := fun p ↦ by
    obtain ⟨k, h, hk⟩ := exists_map_eq_of_isPreaccessibleFor (hpre p.1 p.2) hI Y
      (pullback.fst (f p.1) (f p.2) ≫ v₀ p.1) (pullback.snd (f p.1) (f p.2) ≫ v₀ p.2) (by
        rw [Category.assoc, Category.assoc, hv₀, hv₀, pullback.condition_assoc])
    exact ⟨k, h, by simpa only [Category.assoc] using hk⟩
  choose k hk heq using hpair
  have hJJ : #↥(Set.range k ∪ {i₀}) ≤ π := by
    refine (mk_union_le _ _).trans ?_
    calc #↥(Set.range k) + #↥({i₀} : Set I) ≤ π + π := by
          gcongr
          · refine mk_range_le.trans ?_
            rw [mk_prod, lift_id]
            exact (mul_le_mul' hJ hJ).trans (mul_eq_self hπ).le
          · exact (mk_singleton _).le.trans (one_le_aleph0.trans hπ)
      _ = π := add_eq_self hπ
  obtain ⟨i₁, hi₁⟩ := hI.2 _ hJJ
  have hi₀₁ : i₀ ≤ i₁ := hi₁ (Or.inr rfl)
  have hk₁ : ∀ p, k p ≤ i₁ := fun p ↦ hi₁ (Or.inl ⟨p, rfl⟩)
  obtain ⟨w, hw⟩ : ∃ w : ∀ α, T α ⟶ Y.obj i₁, ∀ α, w α = v₀ α ≫ Y.map (homOfLE hi₀₁) :=
    ⟨_, fun _ ↦ rfl⟩
  have hcompat : ∀ {Z : E} (α β : J) (g₁ : Z ⟶ T α) (g₂ : Z ⟶ T β),
      g₁ ≫ f α = g₂ ≫ f β → g₁ ≫ w α = g₂ ≫ w β := by
    intro Z α β g₁ g₂ hg
    have e : homOfLE hi₀₁ = homOfLE (hk (α, β)) ≫ homOfLE (hk₁ (α, β)) := Subsingleton.elim _ _
    have h1 := congrArg (fun t ↦ pullback.lift g₁ g₂ hg ≫ t ≫ Y.map (homOfLE (hk₁ (α, β))))
      (heq (α, β))
    simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      ← Y.map_comp] at h1
    simp only [hw, e, Y.map_comp]
    simpa only [Category.assoc, Y.map_comp] using h1
  refine ⟨i₁, EffectiveEpiFamily.desc T f w hcompat, ?_⟩
  refine EffectiveEpiFamily.hom_ext T f _ _ fun α ↦ ?_
  rw [EffectiveEpiFamily.fac_assoc, hw, Category.assoc, colimit.w, hv₀]

/-- **I.9.11.2**: let `X` be `π`-preaccessible, `π ≥ ℵ₀`. Suppose that for every `Y` indexed by an
ordered set large compared to `π` and every `u : X → colim Y` there is a strict epimorphic family
`(f_α : T_α → X)` with at most `π` members, with `π`-preaccessible fibre products, such that every
`u f_α` factors through some `Y_i`. Then `X` is `π`-accessible. (In SGA the family is that of the
arrows from objects of `C/X` that factor through some `Y_i ×_Y X`: strict epimorphic by b), c) and
II 2.5, with at most `card ob C/X ≤ π` members.) -/
theorem isAccessibleObject_of_effectiveEpiFamily [HasPullbacks E] (hπ : ℵ₀ ≤ π) {X : E}
    (hX : IsPreaccessibleFor (coyoneda.obj (op X)) π)
    (h : ∀ (I : Type w) [PartialOrder I], IsLargeComparedTo I π → ∀ (Y : I ⥤ E) [HasColimit Y]
      (u : X ⟶ colimit Y), ∃ (J : Type w) (T : J → E) (f : (α : J) → T α ⟶ X),
        EffectiveEpiFamily T f ∧ #J ≤ π ∧
        (∀ α β, IsPreaccessibleFor (coyoneda.obj (op (pullback (f α) (f β)))) π) ∧
        ∀ α, ∃ (i : I) (v : T α ⟶ Y.obj i), v ≫ colimit.ι Y i = f α ≫ u) :
    IsAccessibleObject X π := by
  refine ⟨hX.1, fun I _ hI ↦ ⟨fun {Y} ↦ ?_⟩⟩
  have : HasColimitsOfShape I E := hX.1 I hI
  have hmono := hX.2 I hI Y
  have hpost : ∀ (i : I) (z : X ⟶ Y.obj i), colimit.post Y (coyoneda.obj (op X))
      (colimit.ι (Y ⋙ coyoneda.obj (op X)) i z) = z ≫ colimit.ι Y i := fun i z ↦
    ConcreteCategory.congr_hom (colimit.ι_post Y (coyoneda.obj (op X)) i) z
  have hsurj : Function.Surjective (colimit.post Y (coyoneda.obj (op X))) := fun u ↦ by
    obtain ⟨J, T, f, hf, hJ, hpre, hfac⟩ := h I hI Y u
    obtain ⟨i, u', hu'⟩ := exists_fac_of_effectiveEpiFamily hπ hI Y u hJ T f hpre hfac
    exact ⟨colimit.ι (Y ⋙ coyoneda.obj (op X)) i u', by rw [hpost]; exact hu'⟩
  have : IsIso (colimit.post Y (coyoneda.obj (op X))) :=
    (isIso_iff_bijective _).2 ⟨(mono_iff_injective _).1 hmono, hsurj⟩
  exact preservesColimit_of_isIso_post (coyoneda.obj (op X)) Y

/-- The coprojections of a colimit form an effective epimorphic family. -/
theorem effectiveEpiFamily_colimit_ι {I : Type*} [Category* I] (Y : I ⥤ E) [HasColimit Y] :
    EffectiveEpiFamily (fun i ↦ Y.obj i) (colimit.ι Y) :=
  ⟨⟨{ desc := fun e h ↦ colimit.desc Y
          { pt := _
            ι := { app := e
                   naturality := fun i j f ↦ by
                     have := h j i (Y.map f) (𝟙 _) (by rw [colimit.w, Category.id_comp])
                     simpa using this } }
      fac := fun e h i ↦ colimit.ι_desc _ _
      uniq := fun e h m hm ↦ colimit.hom_ext fun i ↦ by rw [hm, colimit.ι_desc] }⟩⟩

/-- A sieve which covers for the canonical topology is effective epimorphic. -/
theorem effectiveEpimorphic_of_mem_canonicalTopology {X : E} {S : Sieve X}
    (hS : S ∈ Sheaf.canonicalTopology E X) : S.EffectiveEpimorphic :=
  (Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda S).2 fun Y ↦
    Sheaf.isSheaf_yoneda_obj Y S hS

section Family

variable (P : ObjectProperty E) [ObjectProperty.Small.{w} P]

/-- The objects of a small property `P`, indexed by a type in the universe `w`. -/
noncomputable def smallObj (t : Shrink.{w} (Subtype P)) : E := ((equivShrink _).symm t).1

theorem smallObj_mem (t : Shrink.{w} (Subtype P)) : P (smallObj P t) := ((equivShrink _).symm t).2

theorem exists_smallObj_eq {G : E} (hG : P G) : ∃ t, smallObj P t = G :=
  ⟨equivShrink _ ⟨G, hG⟩, by simp [smallObj]⟩

/-- The arrows to `X` from the objects of `P`. -/
abbrev ArrowsFromSmall (X : E) := Σ t : Shrink.{w} (Subtype P), smallObj P t ⟶ X

/-- The arrows to `X` from objects of `P` whose composite with `u : X → colim Y` factors through
some `Y_i`. -/
abbrev FactoringArrows {X : E} {I : Type*} [Category* I] (Y : I ⥤ E) [HasColimit Y]
    (u : X ⟶ colimit Y) :=
  {p : ArrowsFromSmall P X // ∃ (i : I) (v : smallObj P p.1 ⟶ Y.obj i),
    v ≫ colimit.ι Y i = p.2 ≫ u}

variable {P}

/-- 9.11.2, the family: if `P` generates by strict epimorphisms and strict epimorphic sieves are
universal (condition c)), the arrows from objects of `P` to `X` whose composite with
`u : X → colim Y` factors through some `Y_i` form a strict epimorphic family. -/
theorem effectiveEpiFamily_factoringArrows (hP : GeneratesByStrictEpi P)
    (hc : ∀ (X : E) (S : Sieve X), S.EffectiveEpimorphic → S ∈ Sheaf.canonicalTopology E X)
    {X : E} {I : Type*} [Category* I] (Y : I ⥤ E) [HasColimit Y] (u : X ⟶ colimit Y) :
    EffectiveEpiFamily (fun p : FactoringArrows P Y u ↦ smallObj P p.1.1) (fun p ↦ p.1.2) := by
  let K := Sheaf.canonicalTopology E
  have hS : Sieve.ofArrows (fun i ↦ Y.obj i) (colimit.ι Y) ∈ K (colimit Y) :=
    hc _ _ ((Sieve.effectiveEpimorphic_family _ _).2 (effectiveEpiFamily_colimit_ι Y))
  have hR : Sieve.bind (Sieve.pullback u (Sieve.ofArrows (fun i ↦ Y.obj i) (colimit.ι Y))).arrows
      (fun Z _ _ ↦ Sieve.generate (arrowsFrom P Z)) ∈ K X :=
    K.bind_covering (K.pullback_stable u hS) fun Z _ _ ↦ hc _ _ (hP Z)
  rw [← Sieve.effectiveEpimorphic_family]
  refine effectiveEpimorphic_of_mem_canonicalTopology (K.superset_covering ?_ hR)
  rintro W h ⟨Z, h', g, hg, ⟨T₀, k, l, hl, rfl⟩, rfl⟩
  obtain ⟨t, ht⟩ := exists_smallObj_eq P hl
  obtain ⟨i, a, hga⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
  refine ⟨_, k ≫ eqToHom ht.symm, eqToHom ht ≫ l ≫ g,
    Presieve.ofArrows.mk (⟨⟨t, eqToHom ht ≫ l ≫ g⟩, i, eqToHom ht ≫ l ≫ a, ?_⟩ :
      FactoringArrows P Y u), ?_⟩
  · simp only [Category.assoc, hga]
  · simp

end Family

/-- `κ`-preaccessibility is inherited by larger cardinals. -/
theorem IsPreaccessibleFor.mono {F : Type*} [Category F] {f : E ⥤ F} {κ κ' : Cardinal.{w}}
    (h : IsPreaccessibleFor f κ) (hle : κ ≤ κ') : IsPreaccessibleFor f κ' :=
  ⟨h.1.mono hle, fun I _ hI ↦ h.2 I (hI.mono hle)⟩

/-- **I.9.11**, second assertion: let `E` satisfy `L_{κ₀}`, with kernels of double arrows and a
`κ₁`-accessible functor `Ker` (a)), fibre products (b)), and universal strict epimorphic sieves
(c), first alternative); let `C` be a small full subcategory generating by strict epimorphisms.
Then every object of `E` is accessible. -/
theorem exists_isAccessibleObject [HasPullbacks E] [HasLimitsOfShape WalkingParallelPair E]
    (P : ObjectProperty E) [ObjectProperty.Small.{w} P] (hP : GeneratesByStrictEpi P)
    {κ₀ κ₁ : Cardinal.{w}} (hL : SatisfiesL E κ₀)
    (hKer : IsAccessibleFor (lim : (WalkingParallelPair ⥤ E) ⥤ E) κ₁)
    (hc : ∀ (X : E) (S : Sieve X), S.EffectiveEpimorphic → S ∈ Sheaf.canonicalTopology E X)
    (X : E) : ∃ π, IsAccessibleObject X π := by
  have hsep : (ObjectProperty.ofObj (smallObj P)).IsSeparating :=
    hP.isSeparating.of_le fun G hG ↦ by
      obtain ⟨t, rfl⟩ := exists_smallObj_eq P hG
      exact ⟨t⟩
  have hpre : ∀ W : E, ∃ κ, IsPreaccessibleFor (coyoneda.obj (op W)) κ := fun W ↦
    exists_isPreaccessibleFor_coyoneda (smallObj P) hsep hL hKer W
  choose κ hκ using hpre
  have hbdd : BddAbove (Set.range fun p : ArrowsFromSmall P X × ArrowsFromSmall P X ↦
      κ (pullback p.1.2 p.2.2)) := bddAbove_of_small
  set π := max (max ℵ₀ κ₀) (max (κ X) (max #(ArrowsFromSmall P X)
    (⨆ p : ArrowsFromSmall P X × ArrowsFromSmall P X, κ (pullback p.1.2 p.2.2)))) with hπdef
  have hπ₀ : ℵ₀ ≤ π := (le_max_left _ _).trans (le_max_left _ _)
  have hπX : κ X ≤ π := (le_max_left _ _).trans (le_max_right _ _)
  have hπA : #(ArrowsFromSmall P X) ≤ π :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hπp : ∀ p : ArrowsFromSmall P X × ArrowsFromSmall P X, κ (pullback p.1.2 p.2.2) ≤ π :=
    fun p ↦ (le_ciSup hbdd p).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨π, isAccessibleObject_of_effectiveEpiFamily hπ₀ ((hκ X).mono hπX)
    fun I _ hI Y _ u ↦ ?_⟩
  exact ⟨FactoringArrows P Y u, fun p ↦ smallObj P p.1.1, fun p ↦ p.1.2,
    effectiveEpiFamily_factoringArrows hP hc Y u, (mk_subtype_le _).trans hπA,
    fun α β ↦ (hκ _).mono (hπp (α.1, β.1)), fun α ↦ α.2⟩

end SGA.SGA4.ExposeI
