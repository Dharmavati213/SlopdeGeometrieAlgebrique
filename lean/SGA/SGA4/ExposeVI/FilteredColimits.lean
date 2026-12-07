/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Filtered
import SGA.SGA4.ExposeIV.CanonicalTopology
import SGA.SGA4.ExposeVI.CoherentInTopos

/-!
# SGA 4, Exposé VI, 1.23: maps from quasi-compact and coherent objects to filtered colimits

Let `E` be a topos and `X` an object.

* 1.23 (i): `X` is quasi-compact if and only if, for every filtered system `Y`, the map from
  `colim Hom(X, Y i)` to `Hom(X, colim Y i)` is injective.
* 1.23 (ii): if `X` is coherent, and `E` has a generating class of quasi-compact objects, then this
  map is bijective.

"Injective" and "surjective" are said with elements.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E]

/-- Filtered colimits in a topos are exact (II.4.3 (4)). -/
theorem hasExactColimitsOfShape_topos (E : Type u) [Category.{w} E] [hE : IsTopos E] (I : Type w)
    [SmallCategory I] [IsFiltered I] : HasExactColimitsOfShape I E := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE.isGrothendieckTopos
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  have : HasExactColimitsOfShape I (Type w) := ⟨inferInstance⟩
  have := ExposeII.sheaf_hasExactColimitsOfShape (A := Type w) J I
  exact HasExactColimitsOfShape.domain_of_functor I e.functor

/-- Let `Y` be a filtered system with colimit `c`, and `a, b : X → Y i` two maps that become equal
in the colimit. The parts of `X` where `a` and `b` become equal at a later index cover `X`. -/
theorem epimorphicFamily_equalizer {I : Type w} [SmallCategory I] [IsFiltered I] {Y : I ⥤ E}
    {c : Cocone Y} (hc : IsColimit c) {X : E} {i : I} (a b : X ⟶ Y.obj i)
    (h : a ≫ c.ι.app i = b ≫ c.ι.app i) :
    EpimorphicFamily fun j : Under i => equalizer.ι (a ≫ Y.map j.hom) (b ≫ Y.map j.hom) := by
  have hY := hasExactColimitsOfShape_topos E (Under i)
  have : PreservesFiniteLimits (colim (J := Under i) (C := E)) := hY.preservesFiniteLimits
  let Z : Under i ⥤ E := Under.forget i ⋙ Y
  have hcZ : IsColimit (c.whisker (Under.forget i)) :=
    (Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc
  let α : (Functor.const (Under i)).obj X ⟶ Z :=
    { app := fun j => a ≫ Y.map j.hom
      naturality := fun j k f => by
        change 𝟙 X ≫ a ≫ Y.map k.hom = (a ≫ Y.map j.hom) ≫ Y.map f.right
        rw [Category.id_comp, Category.assoc, ← Y.map_comp, Under.w] }
  let β : (Functor.const (Under i)).obj X ⟶ Z :=
    { app := fun j => b ≫ Y.map j.hom
      naturality := fun j k f => by
        change 𝟙 X ≫ b ≫ Y.map k.hom = (b ≫ Y.map j.hom) ≫ Y.map f.right
        rw [Category.id_comp, Category.assoc, ← Y.map_comp, Under.w] }
  have hαβ : colim.map α = colim.map β := by
    refine colimit.hom_ext fun j => ?_
    let e : colimit Z ≅ c.pt := (colimit.isColimit Z).coconePointUniqueUpToIso hcZ
    have he (k : Under i) : colimit.ι Z k ≫ e.hom = c.ι.app k.right :=
      (colimit.isColimit Z).comp_coconePointUniqueUpToIso_hom hcZ k
    rw [← cancel_mono e.hom]
    simp only [colim_map, Category.assoc, ι_colimMap_assoc, he]
    change (a ≫ Y.map j.hom) ≫ c.ι.app j.right = (b ≫ Y.map j.hom) ≫ c.ι.app j.right
    rw [Category.assoc, Category.assoc, c.w, h]
  -- so the equalizer of the two maps of systems has colimit `X`
  let K : Under i ⥤ E := equalizer α β
  let κ : K ⟶ (Functor.const (Under i)).obj X := equalizer.ι α β
  have hiso : Epi (colim.map κ) := by
    have hl := isLimitOfHasEqualizerOfPreservesLimit (colim (J := Under i) (C := E)) α β
    obtain ⟨l, hl₁⟩ := Fork.IsLimit.lift' hl (𝟙 _) (by rw [hαβ])
    have hl₂ : l ≫ colim.map κ = 𝟙 _ := hl₁
    exact epi_of_epi_fac hl₂
  intro T s t hst
  have hκ (j : Under i) : κ.app j ≫ α.app j = κ.app j ≫ β.app j := by
    have := congrArg (fun r => r.app j) (equalizer.condition α β)
    exact this
  have hκ' (j : Under i) : κ.app j ≫ s = κ.app j ≫ t := by
    have e := equalizer.lift_ι (κ.app j) (hκ j)
    have h₁ := hst j
    rw [← e]
    simp only [Category.assoc]
    exact congrArg (fun r => equalizer.lift (κ.app j) (hκ j) ≫ r) h₁
  -- two maps from `X` that agree on all `K j` are equal
  let σ : colimit ((Functor.const (Under i)).obj X) ⟶ X :=
    colimit.desc _ ⟨X, { app := fun _ => 𝟙 X, naturality := fun _ _ _ => rfl }⟩
  have hσ (j : Under i) : colimit.ι ((Functor.const (Under i)).obj X) j ≫ σ = 𝟙 X :=
    colimit.ι_desc _ j
  have hst' : σ ≫ s = σ ≫ t := by
    rw [← cancel_epi (colim.map κ)]
    refine colimit.hom_ext fun j => ?_
    have h₁ : colimit.ι K j ≫ colim.map κ ≫ σ = κ.app j := by
      rw [colim_map, ι_colimMap_assoc, hσ]
      exact Category.comp_id _
    rw [reassoc_of% h₁, reassoc_of% h₁]
    exact hκ' j
  have j₀ : Under i := Under.mk (𝟙 i)
  have := congrArg (fun r => colimit.ι ((Functor.const (Under i)).obj X) j₀ ≫ r) hst'
  simp only [reassoc_of% (hσ j₀)] at this
  exact (Category.id_comp s).symm.trans (this.trans (Category.id_comp t))

/-- VI.1.23 (i), "only if": let `X` be quasi-compact. Two maps to a term of a filtered system that
become equal in the colimit become equal at a later index. -/
theorem IsQuasiCompact.exists_eq {X : E} (hX : IsQuasiCompact X) {I : Type w} [SmallCategory I]
    [IsFiltered I] {Y : I ⥤ E} {c : Cocone Y} (hc : IsColimit c) {i : I} (a b : X ⟶ Y.obj i)
    (h : a ≫ c.ι.app i = b ≫ c.ι.app i) : ∃ (j : I) (u : i ⟶ j), a ≫ Y.map u = b ≫ Y.map u := by
  obtain ⟨s, hs, hs'⟩ := hX _ _ _ (epimorphicFamily_equalizer hc a b h)
  -- one index for finitely many
  classical
  have : Finite s := hs
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  obtain ⟨j, hj⟩ : ∃ j : Under i, ∀ k : s, Nonempty (k.1 ⟶ j) := by
    obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (hs.toFinset)
    exact ⟨j, fun k => hj (by simp)⟩
  refine ⟨j.right, j.hom, hs' _ _ fun k => ?_⟩
  obtain ⟨f⟩ := hj k
  have hw : k.1.hom ≫ f.right = j.hom := Under.w f
  have h₁ := equalizer.condition (a ≫ Y.map k.1.hom) (b ≫ Y.map k.1.hom)
  have h₂ := congrArg (fun r => r ≫ Y.map f.right) h₁
  change equalizer.ι _ _ ≫ a ≫ Y.map j.hom = equalizer.ι _ _ ≫ b ≫ Y.map j.hom
  simpa only [Category.assoc, ← Y.map_comp, hw] using h₂

/-- VI.1.23 (i), "if": suppose that two maps from `X` to a term of a filtered system that become
equal in the colimit become equal at a later index. Then `X` is quasi-compact. -/
theorem isQuasiCompact_of_exists_eq {X : E} (hX : ∀ (I : Type w) [SmallCategory I] [IsFiltered I]
    (Y : I ⥤ E) (c : Cocone Y), IsColimit c → ∀ (i : I) (a b : X ⟶ Y.obj i),
      a ≫ c.ι.app i = b ≫ c.ι.app i → ∃ (j : I) (u : i ⟶ j), a ≫ Y.map u = b ≫ Y.map u) :
    IsQuasiCompact X := by
  rw [isQuasiCompact_iff_directed]
  intro ι _ S hS hc
  let : Preorder ι := Preorder.lift S
  have : IsDirectedOrder ι := ⟨fun i j => hS i j⟩
  -- glue two copies of `X` along `S i`
  let m (i : ι) : (S i : E) ⟶ X := (S i).arrow
  let Y : ι ⥤ E :=
    { obj := fun i => pushout (m i) (m i)
      map := fun {i j} f => pushout.desc (pushout.inl _ _) (pushout.inr _ _) (by
        have hij : i ≤ j := leOfHom f
        have hle : S i ≤ S j := hij
        have h : Subobject.ofLE (S i) (S j) hle ≫ m j = m i := Subobject.ofLE_arrow _
        rw [← h, Category.assoc, Category.assoc, pushout.condition])
      map_id := fun i => by
        refine pushout.hom_ext ?_ ?_
        · rw [pushout.inl_desc, Category.comp_id]
        · rw [pushout.inr_desc, Category.comp_id]
      map_comp := fun f g => by
        refine pushout.hom_ext ?_ ?_
        · rw [pushout.inl_desc, pushout.inl_desc_assoc, pushout.inl_desc]
        · rw [pushout.inr_desc, pushout.inr_desc_assoc, pushout.inr_desc] }
  have hY₁ {i j : ι} (f : i ⟶ j) : pushout.inl (m i) (m i) ≫ Y.map f = pushout.inl _ _ :=
    pushout.inl_desc _ _ _
  have hY₂ {i j : ι} (f : i ⟶ j) : pushout.inr (m i) (m i) ≫ Y.map f = pushout.inr _ _ :=
    pushout.inr_desc _ _ _
  let c : Cocone Y :=
    { pt := X
      ι := { app := fun i => pushout.desc (𝟙 X) (𝟙 X) rfl
             naturality := fun i j f => by
               change Y.map f ≫ pushout.desc (𝟙 X) (𝟙 X) rfl =
                 pushout.desc (𝟙 X) (𝟙 X) rfl ≫ 𝟙 X
               refine Eq.trans ?_ (Category.comp_id _).symm
               refine pushout.hom_ext ?_ ?_
               · rw [reassoc_of% (hY₁ f), pushout.inl_desc, pushout.inl_desc]
               · rw [reassoc_of% (hY₂ f), pushout.inr_desc, pushout.inr_desc] } }
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- the two copies agree in the colimit
  have hs (s : Cocone Y) (i : ι) : pushout.inl (m i) (m i) ≫ s.ι.app i =
        pushout.inl (m i₀) (m i₀) ≫ s.ι.app i₀ ∧
      pushout.inr (m i) (m i) ≫ s.ι.app i = pushout.inl (m i₀) (m i₀) ≫ s.ι.app i₀ := by
    have h₁ (i j : ι) : pushout.inl (m i) (m i) ≫ s.ι.app i =
        pushout.inl (m j) (m j) ≫ s.ι.app j := by
      obtain ⟨k, hik, hjk⟩ := hS i j
      rw [← s.w (homOfLE hik : i ⟶ k), ← s.w (homOfLE hjk : j ⟶ k), reassoc_of% (hY₁ (homOfLE hik)),
        reassoc_of% (hY₁ (homOfLE hjk))]
    have h₂ (i j : ι) : pushout.inr (m i) (m i) ≫ s.ι.app i =
        pushout.inr (m j) (m j) ≫ s.ι.app j := by
      obtain ⟨k, hik, hjk⟩ := hS i j
      rw [← s.w (homOfLE hik : i ⟶ k), ← s.w (homOfLE hjk : j ⟶ k), reassoc_of% (hY₂ (homOfLE hik)),
        reassoc_of% (hY₂ (homOfLE hjk))]
    have h₃ : pushout.inr (m i) (m i) ≫ s.ι.app i = pushout.inl (m i) (m i) ≫ s.ι.app i := by
      refine hc _ _ fun j => ?_
      change m j ≫ pushout.inr (m i) (m i) ≫ s.ι.app i = m j ≫ pushout.inl (m i) (m i) ≫ s.ι.app i
      rw [h₂ i j, h₁ i j, pushout.condition_assoc]
    exact ⟨h₁ i i₀, h₃.trans (h₁ i i₀)⟩
  have hcol : IsColimit c :=
    { desc := fun s => pushout.inl (m i₀) (m i₀) ≫ s.ι.app i₀
      fac := fun s i => by
        change pushout.desc (𝟙 X) (𝟙 X) rfl ≫ _ = _
        refine pushout.hom_ext ?_ ?_
        · rw [pushout.inl_desc_assoc, Category.id_comp, (hs s i).1]
        · rw [pushout.inr_desc_assoc, Category.id_comp, (hs s i).2]
      uniq := fun s f hf => by
        rw [← hf i₀]
        change f = pushout.inl (m i₀) (m i₀) ≫ pushout.desc (𝟙 X) (𝟙 X) rfl ≫ f
        rw [pushout.inl_desc_assoc, Category.id_comp] }
  obtain ⟨j, u, hu⟩ := hX ι Y c hcol i₀ (pushout.inl (m i₀) (m i₀)) (pushout.inr (m i₀) (m i₀)) (by
    change pushout.inl (m i₀) (m i₀) ≫ pushout.desc (𝟙 X) (𝟙 X) rfl =
      pushout.inr (m i₀) (m i₀) ≫ pushout.desc (𝟙 X) (𝟙 X) rfl
    rw [pushout.inl_desc, pushout.inr_desc])
  rw [hY₁, hY₂] at hu
  refine ⟨j, ?_⟩
  have hepi : Epi (S j).arrow := ⟨fun s t hst => by
    have h₁ : pushout.inl (m j) (m j) ≫ pushout.desc s t hst = s := pushout.inl_desc _ _ _
    have h₂ : pushout.inr (m j) (m j) ≫ pushout.desc s t hst = t := pushout.inr_desc _ _ _
    exact h₁.symm.trans ((congrArg (fun r => r ≫ pushout.desc s t hst) hu).trans h₂)⟩
  have := (IsTopos.exactness E).isIso (S j).arrow
  exact Subobject.eq_top_of_isIso_arrow _

/-- VI.1.23 (i). -/
theorem isQuasiCompact_iff_exists_eq (X : E) : IsQuasiCompact X ↔
    ∀ (I : Type w) [SmallCategory I] [IsFiltered I] (Y : I ⥤ E) (c : Cocone Y), IsColimit c →
      ∀ (i : I) (a b : X ⟶ Y.obj i), a ≫ c.ι.app i = b ≫ c.ι.app i →
        ∃ (j : I) (u : i ⟶ j), a ≫ Y.map u = b ≫ Y.map u :=
  ⟨fun h _ _ _ _ _ hc _ a b hab => h.exists_eq hc a b hab, isQuasiCompact_of_exists_eq⟩

/-- VI.1.23 (ii): in a topos with a generating class of quasi-compact objects, a map from a coherent
object to a filtered colimit factors through a term of the system. With `IsQuasiCompact.exists_eq`
this says that `colim Hom(X, Y i) → Hom(X, colim Y i)` is bijective. -/
theorem IsCoherent.exists_fac {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) {X : E} (hX : IsCoherent X) {I : Type w} [SmallCategory I]
    [IsFiltered I] {Y : I ⥤ E} {c : Cocone Y} (hc : IsColimit c) (t : X ⟶ c.pt) :
    ∃ (i : I) (s : X ⟶ Y.obj i), s ≫ c.ι.app i = t := by
  have hcov : EpimorphicFamily fun i => c.ι.app i := fun Z a b hab => hc.hom_ext hab
  obtain ⟨κ, hκ, G, p, hG, hp, hfac⟩ := hX.1.exists_finite_refinement hP (hcov.pullback_snd t)
  choose i l hl using hfac
  -- all lifts at one index
  classical
  obtain ⟨_⟩ := nonempty_fintype κ
  obtain ⟨i₀, hi₀⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  have hi₀' (k : κ) : Nonempty (i k ⟶ i₀) := hi₀ (Finset.mem_image_of_mem i (Finset.mem_univ k))
  obtain ⟨g, hg⟩ : ∃ g : ∀ k, G k ⟶ Y.obj i₀, ∀ k, g k ≫ c.ι.app i₀ = p k ≫ t := by
    refine ⟨fun k => l k ≫ pullback.fst (c.ι.app (i k)) t ≫ Y.map (hi₀' k).some, fun k => ?_⟩
    simp only [Category.assoc]
    rw [c.w, pullback.condition, reassoc_of% (hl k)]
  -- they agree on the fibre products at a later index
  have hagree (k k' : κ) : ∃ (j : I) (u : i₀ ⟶ j),
      (pullback.fst (p k) (p k') ≫ g k) ≫ Y.map u = (pullback.snd (p k) (p k') ≫ g k') ≫ Y.map u :=
    ((isQuasiSeparated_iff X).1 hX.2 (p k) (p k') (hqc _ (hG k)) (hqc _ (hG k'))).exists_eq hc _ _
      (by rw [Category.assoc, Category.assoc, hg, hg, pullback.condition_assoc])
  choose j u hu using hagree
  -- one index for all pairs
  let O : κ × κ → Under i₀ := fun s => Under.mk (u s.1 s.2)
  obtain ⟨j₀, hj₀⟩ := IsFiltered.sup_objs_exists (Finset.univ.image O)
  have hj₀' (k k' : κ) : Nonempty (O (k, k') ⟶ j₀) :=
    hj₀ (Finset.mem_image_of_mem O (Finset.mem_univ (k, k')))
  have hu' (k k' : κ) : pullback.fst (p k) (p k') ≫ g k ≫ Y.map j₀.hom =
      pullback.snd (p k) (p k') ≫ g k' ≫ Y.map j₀.hom := by
    obtain ⟨f⟩ := hj₀' k k'
    have hw : u k k' ≫ f.right = j₀.hom := Under.w f
    have := congrArg (fun r => r ≫ Y.map f.right) (hu k k')
    simpa only [Category.assoc, ← Y.map_comp, hw] using this
  obtain ⟨s, hs, -⟩ := existsUnique_of_isSheaf (P := yoneda.obj (Y.obj j₀.right))
    (Sheaf.isSheaf_yoneda_obj _) hp (fun k => g k ≫ Y.map j₀.hom) (fun k k' Z a b hab => by
      change a ≫ g k ≫ Y.map j₀.hom = b ≫ g k' ≫ Y.map j₀.hom
      have := congrArg (fun r => pullback.lift a b hab ≫ r) (hu' k k')
      simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using this)
  refine ⟨j₀.right, s, hp _ _ fun k => ?_⟩
  have hsk : p k ≫ s = g k ≫ Y.map j₀.hom := hs k
  rw [reassoc_of% hsk, c.w, hg]

end SGA.SGA4.ExposeVI.Topos
