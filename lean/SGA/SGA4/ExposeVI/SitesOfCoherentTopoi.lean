/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeII.CoveringFamilies
import SGA.SGA4.ExposeVI.AlgebraicTopoi

/-!
# SGA 4, Exposé VI, 2.1, 2.1.1, 2.1.2, 2.4.1, 2.4.5: sites of locally coherent topoi

Let `C` be a small site with fibre products, in which every covering sieve contains a finite
covering family. (In SGA: every object of `C` is quasi-compact.) Then the sheaves `ε(X)` are
coherent algebraic objects of the topos of sheaves, and this topos is locally coherent. Conversely
every locally coherent topos comes from such a site.

* 2.1.1: `isCoherent_epsilon`, `isLocallyAlgebraic_sheaf`. 2.1.2: `quasiSeparatedArrow_to_epsilon`.
* 2.1, (i) ⇔ (ii): `isLocallyAlgebraic_iff_exists_site`.
* 2.4.1, 2.4.5 (one direction): `isCoherentTopos_sheaf`.
-/

universe w u u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV ExposeII

section Epsilon

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- The functor `ε` from a small site to the topos of sheaves. -/
noncomputable abbrev epsilon : C ⥤ Sheaf J (Type w) := yoneda ⋙ presheafToSheaf J (Type w)

theorem sheafOfEquiv_comp {X : C} {F G : Sheaf J (Type w)} (t : sheafOf J X ⟶ F) (a : F ⟶ G) :
    sheafOfEquiv J X G (t ≫ a) = a.hom.app (op X) (sheafOfEquiv J X F t) := by
  rw [sheafOfEquiv, sheafOfEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_right]
  exact yonedaEquiv_comp _ _

/-- The objects `ε(X)` generate the topos of sheaves. -/
theorem isSeparating_epsilon : (ObjectProperty.ofObj (epsilon J).obj).IsSeparating := by
  intro F G a b hab
  refine (sheafToPresheaf J (Type w)).map_injective ?_
  ext ⟨X⟩ s
  have h := hab _ ⟨X⟩ ((sheafOfEquiv J X F).symm s)
  have key (c : F ⟶ G) :
      c.hom.app (op X) s = sheafOfEquiv J X G ((sheafOfEquiv J X F).symm s ≫ c) := by
    rw [sheafOfEquiv_comp, Equiv.apply_symm_apply]
  exact (key a).trans ((congrArg (sheafOfEquiv J X G) h).trans (key b).symm)

theorem sheafOfEquiv_map {X Y : C} (v : Y ⟶ X) :
    sheafOfEquiv J Y (sheafOf J X) ((epsilon J).map v) =
      (toSheafify J (yoneda.obj X)).app (op Y) v := by
  rw [sheafOfEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit]
  have h := (sheafificationAdjunction J (Type w)).unit.naturality (yoneda.map v)
  have h' : (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj Y) ≫
      (sheafToPresheaf J (Type w)).map ((epsilon J).map v) =
      yoneda.map v ≫ toSheafify J (yoneda.obj X) := h.symm
  erw [h']
  change (toSheafify J (yoneda.obj X)).app (op Y) (𝟙 Y ≫ v) = _
  rw [Category.id_comp]

variable {J}

/-- A covering sieve `S` of `X` gives an epimorphic family of the `ε(Y) → ε(X)`. -/
theorem epimorphicFamily_of_mem {X : C} {S : Sieve X} (hS : S ∈ J X) :
    EpimorphicFamily fun i : Σ Y, {f : Y ⟶ X // S f} => (epsilon J).map i.2.1 := by
  refine (ofArrows_mem_iff_jointly_epi J (fun i : Σ Y, {f : Y ⟶ X // S f} => i.1)
    (fun i => i.2.1)).1 (J.superset_covering ?_ hS)
  intro Y f hf
  exact Sieve.ofArrows_mk _ (fun i : Σ Y, {f : Y ⟶ X // S f} => i.2.1) ⟨Y, f, hf⟩

/-- A map `ε(V) → ε(X)` comes from maps of `C`, locally on `V`. -/
theorem epimorphicFamily_of_hom {V X : C} (s : (epsilon J).obj V ⟶ (epsilon J).obj X) :
    EpimorphicFamily fun i : Σ W, {f : W ⟶ V // ∃ v : W ⟶ X,
      (epsilon J).map f ≫ s = (epsilon J).map v} => (epsilon J).map i.2.1 := by
  let σ := sheafOfEquiv J V (sheafOf J X) s
  have hS : Presheaf.imageSieve (toSheafify J (yoneda.obj X)) σ ∈ J V :=
    Presheaf.imageSieve_mem J (toSheafify J (yoneda.obj X)) σ
  refine (epimorphicFamily_of_mem hS).of_refine fun i => ⟨⟨i.1, i.2.1, ?_⟩, 𝟙 _,
    Category.id_comp _⟩
  obtain ⟨v, hv⟩ := i.2.2
  refine ⟨v, (sheafOfEquiv J _ _).injective ?_⟩
  refine (sheafOfEquiv_naturality J i.2.1 _ s).trans (Eq.trans ?_ (sheafOfEquiv_map J v).symm)
  exact hv.symm

/-- An object over `ε(X)` is covered by maps `ε(W) → F` whose composites to `ε(X)` come from `C`. -/
theorem exists_epimorphicFamily_epsilon {X : C} {F : Sheaf J (Type w)}
    (s : F ⟶ (epsilon J).obj X) : ∃ (ι : Type w) (W : ι → C) (f : ∀ i, (epsilon J).obj (W i) ⟶ F),
      EpimorphicFamily f ∧ ∀ i, ∃ v : W i ⟶ X, f i ≫ s = (epsilon J).map v := by
  obtain ⟨ι, G, g, hG, hg⟩ := exists_epimorphicFamily (isSeparating_epsilon J) F
  choose V hV using fun i => (ObjectProperty.ofObj_iff _ _).1 (hG i)
  obtain rfl : G = fun i => (epsilon J).obj (V i) := funext fun i => (hV i).symm
  refine ⟨Σ i, Σ W, {f : W ⟶ V i // ∃ v : W ⟶ X,
    (epsilon J).map f ≫ g i ≫ s = (epsilon J).map v}, fun i => i.2.1,
    fun i => (epsilon J).map i.2.2.1 ≫ g i.1, hg.trans fun i => epimorphicFamily_of_hom _, ?_⟩
  rintro ⟨i, W, f, v, hv⟩
  exact ⟨v, (Category.assoc _ _ _).trans hv⟩

/-- If every covering sieve of `X` contains a finite covering family, then `ε(X)` is quasi-compact.
(This is one direction of 1.2.) -/
theorem isQuasiCompact_epsilon {X : C} (hX : ∀ S ∈ J X, ∃ (ι : Type) (_ : Finite ι) (Y : ι → C)
    (g : ∀ k, Y k ⟶ X), Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ J X) :
    IsQuasiCompact ((epsilon J).obj X) := by
  intro ι F f hf
  -- the arrows `V → X` such that `ε(V) → ε(X)` factors through some `F i`
  let S : Sieve X :=
    { arrows := fun V g => ∃ (i : ι) (t : (epsilon J).obj V ⟶ F i), t ≫ f i = (epsilon J).map g
      downward_closed := by
        rintro V V' g ⟨i, t, ht⟩ h
        exact ⟨i, (epsilon J).map h ≫ t, by rw [Category.assoc, ht, ← (epsilon J).map_comp]⟩ }
  have hS : S ∈ J X := by
    choose κ W g hg hfac using fun i => exists_epimorphicFamily_epsilon (f i)
    choose v hv using hfac
    have hc : EpimorphicFamily fun s : Σ i, κ i => (epsilon J).map (v s.1 s.2) :=
      (hf.trans hg).of_refine fun s => ⟨s, 𝟙 _, by rw [Category.id_comp, hv]⟩
    have hm := (ofArrows_mem_iff_jointly_epi J (fun s : Σ i, κ i => W s.1 s.2)
      (fun s => v s.1 s.2)).2 hc
    refine J.superset_covering ?_ hm
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨s⟩
    exact ⟨s.1, g s.1 s.2, hv s.1 s.2⟩
  obtain ⟨κ, _, Y, g, hle, hmem⟩ := hX S hS
  choose i t ht using fun k => hle _ (Sieve.ofArrows_mk Y g k)
  refine ⟨Set.range i, Set.finite_range i, ?_⟩
  have hc : EpimorphicFamily fun k => (epsilon J).map (g k) :=
    (ofArrows_mem_iff_jointly_epi J Y g).1 hmem
  exact hc.of_refine fun k => ⟨⟨i k, k, rfl⟩, t k, ht k⟩

end Epsilon

section Finite

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasPullbacks C]
  (hJ : ∀ ⦃X : C⦄ (S : Sieve X), S ∈ J X → ∃ (ι : Type) (_ : Finite ι) (Y : ι → C)
    (g : ∀ k, Y k ⟶ X), Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ J X)

instance : PreservesFiniteLimits (epsilon J) :=
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  comp_preservesFiniteLimits _ _

theorem isPullback_epsilon {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback ((epsilon J).map (pullback.fst f g)) ((epsilon J).map (pullback.snd f g))
      ((epsilon J).map f) ((epsilon J).map g) :=
  (IsPullback.of_hasPullback f g).map (epsilon J)

include hJ

omit [HasPullbacks C] in
theorem ofObj_epsilon_le : ObjectProperty.ofObj (epsilon J).obj ≤ quasiCompact _ := by
  rintro _ ⟨X⟩
  exact isQuasiCompact_epsilon fun S hS => hJ S hS

/-- VI.2.1.1, first part: if `C` has fibre products and finite coverings, then the objects `ε(X)`
are coherent. -/
theorem isCoherent_epsilon (X : C) : IsCoherent ((epsilon J).obj X) := by
  have hP := isSeparating_epsilon J
  have hqc := ofObj_epsilon_le hJ
  refine ⟨hqc _ ⟨X⟩, (isQuasiSeparated_iff_of_generators hP hqc _).2 ?_⟩
  rintro _ f ⟨Y⟩
  refine (quasiCompactArrow_iff_of_generators hP hqc f).2 ?_
  rintro _ g ⟨Z⟩
  -- cover `ε(Y)` and `ε(Z)` so that the maps to `ε(X)` come from `C`
  obtain ⟨s, hs, hs'⟩ := hqc _ ⟨Y⟩ _ _ _ (epimorphicFamily_of_hom f)
  obtain ⟨t, ht, ht'⟩ := hqc _ ⟨Z⟩ _ _ _ (epimorphicFamily_of_hom g)
  have : Finite s := hs
  have : Finite t := ht
  refine isQuasiCompact_of_epimorphicFamily _ (hs'.pullback_map ht' f g) fun k => ?_
  obtain ⟨a, ha⟩ := k.1.1.2.2
  obtain ⟨b, hb⟩ := k.2.1.2.2
  exact (hqc _ ⟨pullback a b⟩).of_iso
    ((isPullback_epsilon a b).isoPullback ≪≫ (pullback.congrHom ha hb).symm)

/-- VI.2.1.2, first part: every arrow from a quasi-separated sheaf to `ε(X)` is quasi-separated. -/
theorem quasiSeparatedArrow_to_epsilon {X : C} {G : Sheaf J (Type w)} (hG : IsQuasiSeparated G)
    (f : G ⟶ (epsilon J).obj X) : quasiSeparatedArrow _ f := by
  obtain ⟨ι, W, g, hg, hv⟩ := exists_epimorphicFamily_epsilon f
  choose v hv using hv
  refine quasiSeparatedArrow_of_source_cover (isSeparating_epsilon J) (ofObj_epsilon_le hJ) f hg
    (fun i => (isCoherent_epsilon hJ (W i)).1) (fun i j => ?_) hG
  exact (isCoherent_epsilon hJ (pullback (v i) (v j))).2.of_iso
    ((isPullback_epsilon (v i) (v j)).isoPullback ≪≫ (pullback.congrHom (hv i) (hv j)).symm)

/-- VI.2.1.2, second part: the fibre product over `ε(X)` of two quasi-separated sheaves is
quasi-separated. -/
theorem isQuasiSeparated_pullback_epsilon {X : C} {G H : Sheaf J (Type w)}
    (hG : IsQuasiSeparated G) (hH : IsQuasiSeparated H) (f : G ⟶ (epsilon J).obj X)
    (g : H ⟶ (epsilon J).obj X) : IsQuasiSeparated (pullback f g) :=
  QuasiSeparatedArrow.source (MorphismProperty.pullback_snd _ _
    (quasiSeparatedArrow_to_epsilon hJ hG f)) hH

/-- VI.2.4.1, site case: the objects `ε(X)` are algebraic. -/
theorem isAlgebraicObject_epsilon (X : C) : IsAlgebraicObject ((epsilon J).obj X) := by
  rw [isAlgebraicObject_iff]
  refine ⟨fun Y _ => ?_, fun Y f hY => quasiSeparatedArrow_to_epsilon hJ hY f⟩
  obtain ⟨ι, G, g, hG, hg⟩ := exists_epimorphicFamily (isSeparating_epsilon J) Y
  refine ⟨ι, G, g, fun i => ?_, hg⟩
  obtain ⟨V, hV⟩ := (ObjectProperty.ofObj_iff _ _).1 (hG i)
  rw [← hV]
  exact isCoherent_epsilon hJ V

/-- VI.2.1.1, second part: the coherent sheaves that lie over some `ε(X)` are stable under fibre
products. -/
theorem isCoherent_pullback_over_epsilon {F G H : Sheaf J (Type w)} (f : G ⟶ F) (g : H ⟶ F)
    (hF : IsCoherent F) (hF' : ∃ X, Nonempty (F ⟶ (epsilon J).obj X)) (hG : IsCoherent G)
    (hH : IsCoherent H) : IsCoherent (pullback f g) ∧
      ∃ X, Nonempty (pullback f g ⟶ (epsilon J).obj X) := by
  obtain ⟨X, ⟨t⟩⟩ := hF'
  exact ⟨(isAlgebraicObject_epsilon hJ X).isCoherent_pullback t f g hG hH hF.2,
    X, ⟨pullback.fst f g ≫ f ≫ t⟩⟩

/-- VI.2.1.1, last part: the coherent sheaves that lie over some `ε(X)` generate. -/
theorem isSeparating_coherent_over_epsilon : ObjectProperty.IsSeparating
    fun F : Sheaf J (Type w) => IsCoherent F ∧ ∃ X, Nonempty (F ⟶ (epsilon J).obj X) :=
  (isSeparating_epsilon J).of_le fun F hF => by
    obtain ⟨X⟩ := hF
    exact ⟨isCoherent_epsilon hJ X, X, ⟨𝟙 _⟩⟩

/-- VI.2.1, (ii) ⇒ (i): the topos of sheaves on a small site with fibre products and finite
coverings is locally coherent. -/
theorem isLocallyAlgebraic_sheaf : IsLocallyAlgebraic (Sheaf J (Type w)) :=
  ⟨_, isSeparating_coherent_over_epsilon hJ, fun _ h => h.1.1, fun _ _ _ f g hX hY hZ =>
    isCoherent_pullback_over_epsilon hJ f g hZ.1 hZ.2 hX.1 hY.1⟩

/-- VI.2.4.1 and 2.4.5: if the site also has a final object, its topos is coherent. -/
theorem isCoherentTopos_sheaf [HasTerminal C] : IsCoherentTopos (Sheaf J (Type w)) := by
  have e : (epsilon J).obj (⊤_ C) ≅ ⊤_ _ := PreservesTerminal.iso (epsilon J)
  have h := (isCoherentTopos_over_iff _).2
    ⟨isCoherent_epsilon hJ (⊤_ C), isAlgebraicObject_epsilon hJ (⊤_ C)⟩
  obtain ⟨h₁, h₂⟩ := (isCoherentTopos_over_iff _).1 h
  exact ⟨isAlgebraic_iff_top.2 (h₂.of_hom e.inv), h₁.of_iso e⟩

end Finite

section Equivalence

/-- "Locally coherent" passes through an equivalence of topoi. -/
theorem IsLocallyAlgebraic.of_equivalence {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'}
    [Category.{w} E'] [IsTopos E'] (e : E ≌ E') (hE : IsLocallyAlgebraic E) :
    IsLocallyAlgebraic E' := by
  obtain ⟨P, hP, hqc, hpb⟩ := hE
  refine ⟨P.isoClosure.inverseImage e.inverse, fun X Y a b hab => ?_, fun X hX => ?_, ?_⟩
  · refine e.inverse.map_injective (hP _ _ fun G hG t => ?_)
    have h := hab (e.functor.obj G) ⟨G, hG, ⟨(e.unitIso.app G).symm⟩⟩
      (e.functor.map t ≫ e.counit.app X)
    have h' := congrArg (fun s => e.unit.app G ≫ e.inverse.map s) h
    simpa using h'
  · obtain ⟨Z, hZ, ⟨i⟩⟩ := hX
    exact (isQuasiCompact_map_iff e.symm X).1 ((hqc Z hZ).of_iso i.symm)
  · rintro X Y Z f g ⟨X', hX, ⟨iX⟩⟩ ⟨Y', hY, ⟨iY⟩⟩ ⟨Z', hZ, ⟨iZ⟩⟩
    have e₁ := ((IsPullback.of_hasPullback f g).map e.inverse).isoPullback
    refine ⟨pullback (iX.inv ≫ e.inverse.map f ≫ iZ.hom) (iY.inv ≫ e.inverse.map g ≫ iZ.hom),
      hpb _ _ hX hY hZ, ⟨e₁ ≪≫ asIso (pullback.map _ _ _ _ iX.hom iY.hom iZ.hom ?_ ?_)⟩⟩
    · exact (iX.hom_inv_id_assoc _).symm
    · exact (iY.hom_inv_id_assoc _).symm

/-- VI.2.1, (i) ⇔ (ii): a topos is locally coherent if and only if it is equivalent to the topos of
sheaves on a small site with fibre products in which every covering sieve contains a finite covering
family. (SGA allows large sites in (ii) and says that a small one can be chosen.) -/
theorem isLocallyAlgebraic_iff_exists_site (E : Type u) [Category.{w} E] [hE : IsTopos E] :
    IsLocallyAlgebraic E ↔
      ∃ (D : Type w) (_ : SmallCategory D) (K : GrothendieckTopology D), HasPullbacks D ∧
        (∀ ⦃X : D⦄ (S : Sieve X), S ∈ K X → ∃ (ι : Type) (_ : Finite ι) (Y : ι → D)
          (g : ∀ k, Y k ⟶ X), Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ K X) ∧
        Nonempty (E ≌ Sheaf K (Type w)) := by
  constructor
  · intro h
    obtain ⟨C, _, J, ⟨e⟩⟩ := hE.isGrothendieckTopos
    obtain ⟨D, _, K, hD, hK, ⟨e'⟩⟩ := exists_site_of_isLocallyAlgebraicTopos
      ((isLocallyAlgebraic_iff_sheaf J).1 (h.of_equivalence e))
    exact ⟨D, inferInstance, K, hD, hK, ⟨e.trans e'⟩⟩
  · rintro ⟨D, _, K, _, hK, ⟨e⟩⟩
    exact (isLocallyAlgebraic_sheaf hK).of_equivalence e.symm

end Equivalence

end SGA.SGA4.ExposeVI.Topos
