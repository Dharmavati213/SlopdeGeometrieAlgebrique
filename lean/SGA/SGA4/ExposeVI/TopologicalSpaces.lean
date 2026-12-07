/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.NoetherianSpace
import SGA.SGA4.ExposeVI.NoetherianTopoi
import SGA.SGA4.ExposeVI.QuasiCompactExamples
import SGA.SGA4.ExposeVI.SitesOfCoherentTopoi

/-!
# SGA 4, Exposé VI, 2.4.7 and 2.15: the topos of a topological space

Let `T` be a topological space and `Top(T)` the topos of sheaves of sets on `T`.

* 1.2, for small sites: `ε(X)` is quasi-compact if and only if `X` is
  (`isQuasiCompact_epsilon_iff`).
* Every subobject of `ε(U)` is `ε(V)` for an open subset `V` of `U` (`exists_opens_of_mono`).
* 2.4.7: `Top(T)` is locally coherent if and only if it is algebraic, if and only if `T` has a base of
  quasi-compact open subsets `U i` such that `U j ∩ U k` is quasi-compact if `U j` and `U k` are
  contained in one `U i` (`isLocallyAlgebraic_opens_tfae`).
* 2.15: `T` is noetherian if and only if `Top(T)` is, if and only if the final object of `Top(T)` is
  noetherian, or prenoetherian; `T` is a union of noetherian open subsets if and only if `Top(T)` is
  locally noetherian.
* 2.14, last part: in a topos with a generating class of quasi-compact objects, every object is the
  union of its quasi-compact subobjects, which form a directed set; they are prenoetherian if the
  topos is locally noetherian.
-/

universe w u

open CategoryTheory Limits TopologicalSpace

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV ExposeII

section Sites

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- VI.1.2, for small sites: `ε(X)` is a quasi-compact sheaf if and only if `X` is a quasi-compact
object of the site. -/
theorem isQuasiCompact_epsilon_iff (X : C) :
    IsQuasiCompact ((epsilon J).obj X) ↔ J.IsQuasiCompactObject X := by
  rw [isQuasiCompactObject_iff_sieve]
  constructor
  · intro h S hS
    obtain ⟨s, hs, hc⟩ := h _ _ _ (epimorphicFamily_of_mem hS)
    have := hs.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
    refine ⟨n, fun i => (e.symm i).1.1, fun i => (e.symm i).1.2.1, fun i => (e.symm i).1.2.2, ?_⟩
    exact (ofArrows_mem_iff_jointly_epi J _ _).2 (hc.reindex e.symm e.symm.surjective)
  · intro h
    refine isQuasiCompact_epsilon fun S hS => ?_
    obtain ⟨n, Y, f, hf, hc⟩ := h S hS
    refine ⟨Fin n, inferInstance, Y, f, ?_, hc⟩
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hf i

end Sites

section General

variable {E : Type u} [Category.{w} E] [IsTopos E]

/-- If the members of an epimorphic family of arrows to `A` factor through a monomorphism `m`, after
composition with `f`, then `f` factors through `m`. -/
theorem exists_factor_of_epimorphicFamily {ι : Type*} {A' : ι → E} {A B X : E} {p : ∀ i, A' i ⟶ A}
    (hp : EpimorphicFamily p) (m : B ⟶ X) [Mono m] (f : A ⟶ X)
    (h : ∀ i, ∃ t : A' i ⟶ B, t ≫ m = p i ≫ f) : ∃ t : A ⟶ B, t ≫ m = f := by
  choose t ht using h
  have hepi : Epi (pullback.snd m f) := ⟨fun a b hab => hp _ _ fun i => by
    rw [← pullback.lift_snd (t i) (p i) (ht i), Category.assoc, hab, Category.assoc]⟩
  have := isIso_of_mono_of_epi (pullback.snd m f)
  refine ⟨inv (pullback.snd m f) ≫ pullback.fst m f, ?_⟩
  rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

/-- VI.2.14, last part, and VI.1.5.3: in a topos with a generating class of quasi-compact objects, the
quasi-compact subobjects of an object `X` form an epimorphic family. -/
theorem epimorphicFamily_quasiCompact_subobjects {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) (X : E) :
    EpimorphicFamily fun S : {S : Subobject X // IsQuasiCompact (S : E)} => S.1.arrow := by
  obtain ⟨ι, G, f, hG, hf⟩ := exists_epimorphicFamily hP X
  refine hf.of_refine fun i => ?_
  obtain ⟨Q, π, m, hπ, hm, hfac⟩ := exists_epi_mono (f i)
  have hQ : IsQuasiCompact Q := IsQuasiCompact.of_epi π (hqc _ (hG i))
  refine ⟨⟨Subobject.mk m, hQ.of_iso (Subobject.underlyingIso m).symm⟩,
    π ≫ (Subobject.underlyingIso m).inv, ?_⟩
  rw [Category.assoc, Subobject.underlyingIso_arrow, hfac]

/-- VI.2.14, last part: the quasi-compact subobjects of an object form a directed set. -/
theorem directed_quasiCompact_subobjects (X : E) :
    Directed (· ≤ ·) fun S : {S : Subobject X // IsQuasiCompact (S : E)} => S.1 := by
  intro S T
  -- the image of the sum of the two
  let F : ULift.{w} Bool → E := fun b => bif b.down then (S.1 : E) else (T.1 : E)
  let f : ∀ b, F b ⟶ X := fun b => match b with
    | ⟨true⟩ => S.1.arrow
    | ⟨false⟩ => T.1.arrow
  obtain ⟨Q, π, m, hπ, hm, hfac⟩ := exists_epi_mono (Sigma.desc f)
  have hF : IsQuasiCompact (∐ F) := isQuasiCompact_sigma F (by
    rintro ⟨_ | _⟩
    exacts [T.2, S.2])
  have hQ : IsQuasiCompact Q := IsQuasiCompact.of_epi π hF
  have hle : ∀ b, f b = (Sigma.ι F b ≫ π) ≫ m := fun b => by
    rw [Category.assoc, hfac, Sigma.ι_desc]
  refine ⟨⟨Subobject.mk m, hQ.of_iso (Subobject.underlyingIso m).symm⟩, ?_, ?_⟩
  · exact Subobject.le_mk_of_comm (Sigma.ι F ⟨true⟩ ≫ π) (hle ⟨true⟩).symm
  · exact Subobject.le_mk_of_comm (Sigma.ι F ⟨false⟩ ≫ π) (hle ⟨false⟩).symm

/-- VI.2.14, last part: in a locally noetherian topos, every object is the union of its prenoetherian
subobjects. They are the quasi-compact ones, which form a directed set. -/
theorem IsLocallyNoetherian.epimorphicFamily_prenoetherian_subobjects (hE : IsLocallyNoetherian E)
    (X : E) : EpimorphicFamily fun S : {S : Subobject X // IsPrenoetherian (S : E)} => S.1.arrow :=
  (epimorphicFamily_quasiCompact_subobjects hE.isSeparating prenoetherian_le X).of_refine
    fun S => ⟨⟨S.1, hE.quasiCompact_le _ S.2⟩, 𝟙 _, Category.id_comp _⟩

end General

section Spaces

variable {T : Type u} [TopologicalSpace T]

local notation "𝓣" => Opens.grothendieckTopology T

local instance : PreservesFiniteLimits (epsilon 𝓣) :=
  have : HasSheafify 𝓣 (Type u) := inferInstanceAs (HasSheafify 𝓣 (Type (max u u)))
  comp_preservesFiniteLimits _ _

/-- VI.1.6.1, in terms of sheaves: `ε(U)` is quasi-compact if and only if `U` is compact. -/
theorem isQuasiCompact_epsilon_opens_iff (U : Opens T) :
    IsQuasiCompact ((epsilon 𝓣).obj U) ↔ IsCompact (U : Set T) :=
  (isQuasiCompact_epsilon_iff U).trans (isQuasiCompactObject_opens_iff U)

instance mono_epsilon_map {U V : Opens T} (f : U ⟶ V) : Mono ((epsilon 𝓣).map f) :=
  have : Mono f := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  inferInstance

/-- If there is a map `ε(U) → ε(V)`, then `U` is contained in `V`. -/
theorem le_of_hom_epsilon {U V : Opens T} (s : (epsilon 𝓣).obj U ⟶ (epsilon 𝓣).obj V) : U ≤ V := by
  intro x hx
  have h := (ofArrows_mem_iff_jointly_epi 𝓣 _ _).2 (epimorphicFamily_of_hom s)
  obtain ⟨W, f, hf, hxW⟩ := h x hx
  obtain ⟨⟨W', f', v, _⟩, a, _⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
  exact leOfHom v (leOfHom a hxW)

/-- The object `ε(V)` has at most one map from each sheaf: it is an open of the topos. -/
theorem subsingleton_hom_epsilon (F : Sheaf 𝓣 (Type u)) (V : Opens T) :
    Subsingleton (F ⟶ (epsilon 𝓣).obj V) := by
  have hT : IsTerminal ((epsilon 𝓣).obj (⊤ : Opens T)) :=
    IsTerminal.isTerminalObj (epsilon 𝓣) _ isTerminalTop
  exact ⟨fun a b => by
    rw [← cancel_mono ((epsilon 𝓣).map (homOfLE (le_top : V ≤ ⊤)))]
    exact hT.hom_ext _ _⟩

/-- A family of open subsets of `U` gives an epimorphic family of the `ε(V i) → ε(U)` if and only if
it covers `U`. -/
theorem epimorphicFamily_epsilon_iff {ι : Type*} {U : Opens T} (V : ι → Opens T)
    (f : ∀ i, V i ⟶ U) :
    EpimorphicFamily (fun i => (epsilon 𝓣).map (f i)) ↔ ∀ x ∈ U, ∃ i, x ∈ V i := by
  refine (ofArrows_mem_iff_jointly_epi 𝓣 V f).symm.trans ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨W, g, hg, hxW⟩ := h x hx
    obtain ⟨i, a, _⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
    exact ⟨i, leOfHom a hxW⟩
  · obtain ⟨i, hi⟩ := h x hx
    exact ⟨V i, f i, Sieve.ofArrows_mk V f i, hi⟩

/-- Every subobject of `ε(U)` is `ε(V)` for an open subset `V` of `U`. For `U = T` this is IV.8.4.1:
the opens of the topos are the open subsets of `T`. -/
theorem exists_opens_of_mono {U : Opens T} {Q : Sheaf 𝓣 (Type u)} (m : Q ⟶ (epsilon 𝓣).obj U)
    [Mono m] : ∃ V : Opens T, ∃ h : V ≤ U, ∃ e : Q ≅ (epsilon 𝓣).obj V,
      e.hom ≫ (epsilon 𝓣).map (homOfLE h) = m := by
  obtain ⟨ι, W, f, hf, hv⟩ := exists_epimorphicFamily_epsilon m
  choose v hv using hv
  let V : Opens T := ⨆ i, W i
  have hVU : V ≤ U := iSup_le fun i => leOfHom (v i)
  have hWV : ∀ i, W i ≤ V := le_iSup W
  obtain ⟨a, ha⟩ := exists_factor_of_epimorphicFamily hf ((epsilon 𝓣).map (homOfLE hVU)) m
    fun i => ⟨(epsilon 𝓣).map (homOfLE (hWV i)), by
      rw [hv i, ← Functor.map_comp]
      rfl⟩
  have hcov : EpimorphicFamily fun i => (epsilon 𝓣).map (homOfLE (hWV i)) :=
    (epimorphicFamily_epsilon_iff W _).2 fun x hx => Opens.mem_iSup.1 hx
  obtain ⟨b, hb⟩ := exists_factor_of_epimorphicFamily hcov m ((epsilon 𝓣).map (homOfLE hVU))
    fun i => ⟨f i, by
      rw [hv i, ← Functor.map_comp]
      rfl⟩
  refine ⟨V, hVU, ⟨a, b, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono m, Category.assoc, hb, ha, Category.id_comp]
  · rw [← cancel_mono ((epsilon 𝓣).map (homOfLE hVU)), Category.assoc, ha, hb, Category.id_comp]

/-- `ε(V ∩ W)` is the fibre product of `ε(V)` and `ε(W)`, over any sheaf `ε(U)`. -/
noncomputable def pullbackEpsilonIso {U V W : Opens T}
    (a : (epsilon 𝓣).obj V ⟶ (epsilon 𝓣).obj U) (b : (epsilon 𝓣).obj W ⟶ (epsilon 𝓣).obj U) :
    pullback a b ≅ (epsilon 𝓣).obj (V ⊓ W) := by
  have hV : V ≤ U := le_of_hom_epsilon a
  have hW : W ≤ U := le_of_hom_epsilon b
  have sq : IsPullback (homOfLE (inf_le_left : V ⊓ W ≤ V)) (homOfLE (inf_le_right : V ⊓ W ≤ W))
      (homOfLE hV) (homOfLE hW) :=
    ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => homOfLE (le_inf (leOfHom s.fst) (leOfHom s.snd)))
      (fun s => Subsingleton.elim _ _) (fun s => Subsingleton.elim _ _)
      (fun s _ _ _ => Subsingleton.elim _ _)⟩⟩
  have := subsingleton_hom_epsilon ((epsilon 𝓣).obj V) U
  have := subsingleton_hom_epsilon ((epsilon 𝓣).obj W) U
  exact pullback.congrHom (Subsingleton.elim _ _) (Subsingleton.elim _ _) ≪≫
    (sq.map (epsilon 𝓣)).isoPullback.symm

/-- The class of the sheaves `ε(U)`, for the open subsets `U` with a property `p`. -/
def opensWith (p : Opens T → Prop) : ObjectProperty (Sheaf 𝓣 (Type u)) :=
  fun F => ∃ U : Opens T, p U ∧ Nonempty (F ≅ (epsilon 𝓣).obj U)

theorem isSeparating_opensWith {p : Opens T → Prop}
    (hp : ∀ (U : Opens T), ∀ x ∈ U, ∃ V, p V ∧ V ≤ U ∧ x ∈ V) : (opensWith p).IsSeparating := by
  intro F G a b hab
  refine isSeparating_epsilon 𝓣 a b ?_
  rintro _ ⟨U⟩ t
  choose V hV hVU hxV using hp U
  have hc : EpimorphicFamily fun x : U => (epsilon 𝓣).map (homOfLE (hVU x.1 x.2)) :=
    (epimorphicFamily_epsilon_iff (fun x : U => V x.1 x.2) _).2 fun x hx => ⟨⟨x, hx⟩, hxV x hx⟩
  refine hc _ _ fun x => ?_
  have h := hab _ ⟨V x.1 x.2, hV _ _, ⟨Iso.refl _⟩⟩ ((epsilon 𝓣).map (homOfLE (hVU x.1 x.2)) ≫ t)
  simpa only [Category.assoc] using h

theorem opensWith_pullback {p : Opens T → Prop}
    (hp : ∀ U V W, p U → p V → p W → V ≤ U → W ≤ U → p (V ⊓ W)) ⦃X Y Z : Sheaf 𝓣 (Type u)⦄
    (f : X ⟶ Z) (g : Y ⟶ Z) (hX : opensWith p X) (hY : opensWith p Y) (hZ : opensWith p Z) :
    opensWith p (pullback f g) := by
  obtain ⟨V, hV, ⟨v⟩⟩ := hX
  obtain ⟨W, hW, ⟨w⟩⟩ := hY
  obtain ⟨U, hU, ⟨u⟩⟩ := hZ
  let a : (epsilon 𝓣).obj V ⟶ (epsilon 𝓣).obj U := v.inv ≫ f ≫ u.hom
  let b : (epsilon 𝓣).obj W ⟶ (epsilon 𝓣).obj U := w.inv ≫ g ≫ u.hom
  refine ⟨V ⊓ W, hp U V W hU hV hW (le_of_hom_epsilon a) (le_of_hom_epsilon b), ⟨?_ ≪≫
    pullbackEpsilonIso a b⟩⟩
  exact asIso (pullback.map f g a b v.hom w.hom u.hom (by simp [a]) (by simp [b]))

theorem opensWith_equalizer {p : Opens T → Prop} ⦃X Y : Sheaf 𝓣 (Type u)⦄ (a b : X ⟶ Y)
    (hX : opensWith p X) (hY : opensWith p Y) : opensWith p (equalizer a b) := by
  obtain ⟨U, _, ⟨u⟩⟩ := hY
  obtain ⟨V, hV, ⟨v⟩⟩ := hX
  have hab : a = b := by
    rw [← cancel_mono u.hom]
    have := subsingleton_hom_epsilon X U
    exact Subsingleton.elim _ _
  subst hab
  exact ⟨V, hV, ⟨equalizer.isoSourceOfSelf a ≪≫ v⟩⟩

/-- In a locally coherent topos `Top(T)`, every point `x` of an open subset `U` has an open
neighbourhood `V` in `U` such that `ε(V)` is coherent. -/
theorem exists_isCoherent_epsilon (hE : IsLocallyAlgebraic (Sheaf 𝓣 (Type u))) (U : Opens T) (x : T)
    (hx : x ∈ U) : ∃ V : Opens T, V ≤ U ∧ x ∈ V ∧ IsCoherent ((epsilon 𝓣).obj V) := by
  -- a neighbourhood `W` such that `ε(W)` is quasi-separated
  obtain ⟨W, hWU, hxW, hW⟩ : ∃ W : Opens T, W ≤ U ∧ x ∈ W ∧
      IsQuasiSeparated ((epsilon 𝓣).obj W) := by
    obtain ⟨ι, G, g, hG, hg⟩ := hE.exists_cover ((epsilon 𝓣).obj U)
    choose κ W f hf hv using fun i => exists_epimorphicFamily_epsilon (g i)
    choose v hv using hv
    have hc : EpimorphicFamily fun k : Σ i, κ i => (epsilon 𝓣).map (v k.1 k.2) := by
      have := hg.trans hf
      refine this.of_refine fun k => ⟨k, 𝟙 _, ?_⟩
      rw [hv, Category.id_comp]
    obtain ⟨k, hk⟩ := (epimorphicFamily_epsilon_iff _ _).1 hc x hx
    refine ⟨W k.1 k.2, leOfHom (v k.1 k.2), hk, ?_⟩
    have hm : Mono (f k.1 k.2) := by
      have : Mono (f k.1 k.2 ≫ g k.1) := by
        rw [hv]
        infer_instance
      exact mono_of_mono _ (g k.1)
    exact (hG k.1).1.2.of_mono (f k.1 k.2)
  -- the image in `ε(W)` of a coherent sheaf
  obtain ⟨ι, G, g, hG, hg⟩ := hE.exists_cover ((epsilon 𝓣).obj W)
  choose Q π m hπ hm hfac using fun i => exists_epi_mono (g i)
  choose V hVW e he using fun i => exists_opens_of_mono (m i)
  have hc : EpimorphicFamily fun i => (epsilon 𝓣).map (homOfLE (hVW i)) :=
    hg.of_refine fun i => ⟨i, π i ≫ (e i).hom, by rw [Category.assoc, he, hfac]⟩
  obtain ⟨i, hi⟩ := (epimorphicFamily_epsilon_iff _ _).1 hc x hxW
  refine ⟨V i, (hVW i).trans hWU, hi, ?_, hW.of_mono ((epsilon 𝓣).map (homOfLE (hVW i)))⟩
  exact (IsQuasiCompact.of_epi (π i) (hG i).1.1).of_iso (e i)

variable (T) in
/-- VI.2.4.7: for a topological space `T`, the topos `Top(T)` is locally coherent, if and only if it
is algebraic, if and only if `T` has a base of compact open subsets such that the intersection of two
members contained in a third member is compact. ("Compact" does not include "Hausdorff".) -/
theorem isLocallyAlgebraic_opens_tfae : List.TFAE
    [IsLocallyAlgebraic (Sheaf 𝓣 (Type u)), IsAlgebraic (Sheaf 𝓣 (Type u)),
      ∃ B : Set (Opens T), Opens.IsBasis B ∧ (∀ U ∈ B, IsCompact (U : Set T)) ∧
        ∀ U ∈ B, ∀ V ∈ B, ∀ W ∈ B, V ≤ U → W ≤ U → IsCompact ((V ⊓ W : Opens T) : Set T)] := by
  tfae_have 2 → 1 := fun h => h.isLocallyAlgebraic
  tfae_have 1 → 3 := by
    intro hE
    refine ⟨{V | IsCoherent ((epsilon 𝓣).obj V)}, ?_, fun U hU =>
      (isQuasiCompact_epsilon_opens_iff U).1 hU.1, fun U hU V hV W hW hVU hWU => ?_⟩
    · rw [Opens.isBasis_iff_nbhd]
      intro U x hx
      obtain ⟨V, hVU, hxV, hV⟩ := exists_isCoherent_epsilon hE U x hx
      exact ⟨V, hV, hxV, hVU⟩
    · rw [← isQuasiCompact_epsilon_opens_iff]
      have h := (isQuasiSeparated_iff _).1 hU.2 ((epsilon 𝓣).map (homOfLE hVU))
        ((epsilon 𝓣).map (homOfLE hWU)) hV.1 hW.1
      exact h.of_iso (pullbackEpsilonIso _ _)
  tfae_have 3 → 2 := by
    rintro ⟨B, hB, hBc, hBi⟩
    -- the compact open subsets that are contained in a member of the base
    let p : Opens T → Prop := fun U => IsCompact (U : Set T) ∧ ∃ V ∈ B, U ≤ V
    refine isAlgebraic_iff_exists.2 ⟨opensWith p, isSeparating_opensWith fun U x hx => ?_, ?_,
      opensWith_pullback ?_, fun _ _ a b hX hY => opensWith_equalizer a b hX hY⟩
    · obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 hB hx
      exact ⟨V, ⟨hBc V hV, V, hV, le_rfl⟩, hVU, hxV⟩
    · rintro F ⟨U, hU, ⟨e⟩⟩
      exact ((isQuasiCompact_epsilon_opens_iff U).2 hU.1).of_iso e.symm
    · rintro U V W ⟨hU, U', hU', hUU'⟩ ⟨hV, -⟩ ⟨hW, -⟩ hVU hWU
      refine ⟨?_, U', hU', (inf_le_left.trans hVU).trans hUU'⟩
      -- both are finite unions of members of the base that are contained in `U'`
      have key : ∀ O : Opens T, IsCompact (O : Set T) → ∃ s : Set (Opens T), s.Finite ∧
          (∀ A ∈ s, A ∈ B ∧ A ≤ O) ∧ (O : Set T) = ⋃ A ∈ s, (A : Set T) := by
        intro O hO
        choose A hA hxA hAO using fun x : O => Opens.isBasis_iff_nbhd.1 hB x.2
        obtain ⟨t, ht⟩ := hO.elim_finite_subcover (fun x : O => (A x : Set T)) (fun x => (A x).2)
          (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxA _⟩)
        refine ⟨A '' (t : Set O), t.finite_toSet.image _, ?_, ?_⟩
        · rintro _ ⟨x, _, rfl⟩
          exact ⟨hA x, hAO x⟩
        · refine Set.Subset.antisymm (fun y hy => ?_) ?_
          · obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
            exact Set.mem_iUnion₂.2 ⟨A x, ⟨x, hx, rfl⟩, hyx⟩
          · refine Set.iUnion₂_subset ?_
            rintro _ ⟨x, _, rfl⟩
            exact hAO x
      obtain ⟨s, hs, hs', hVs⟩ := key V hV
      obtain ⟨t, ht, ht', hWt⟩ := key W hW
      have h : ((V ⊓ W : Opens T) : Set T) = ⋃ A ∈ s, ⋃ A' ∈ t, ((A ⊓ A' : Opens T) : Set T) := by
        rw [Opens.coe_inf, hVs, hWt]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Opens.coe_inf, SetLike.mem_coe]
        constructor
        · rintro ⟨⟨A, hA, hxA⟩, A', hA', hxA'⟩
          exact ⟨A, hA, A', hA', hxA, hxA'⟩
        · rintro ⟨A, hA, A', hA', hxA, hxA'⟩
          exact ⟨⟨A, hA, hxA⟩, A', hA', hxA'⟩
      rw [h]
      refine hs.isCompact_biUnion fun A hA => ht.isCompact_biUnion fun A' hA' => ?_
      exact hBi U' hU' A (hs' A hA).1 A' (ht' A' hA').1
        (((hs' A hA).2.trans hVU).trans hUU') (((ht' A' hA').2.trans hWU).trans hUU')
  tfae_finish

/-- VI.2.15: `ε(U)` is prenoetherian if and only if all open subsets of `U` are compact. -/
theorem isPrenoetherian_epsilon_iff (U : Opens T) : IsPrenoetherian ((epsilon 𝓣).obj U) ↔
    ∀ V : Opens T, V ≤ U → IsCompact (V : Set T) := by
  constructor
  · intro h V hVU
    exact (isQuasiCompact_epsilon_opens_iff V).1 (h ((epsilon 𝓣).map (homOfLE hVU)))
  · intro h S f _
    obtain ⟨V, hVU, e, _⟩ := exists_opens_of_mono f
    exact ((isQuasiCompact_epsilon_opens_iff V).2 (h V hVU)).of_iso e.symm

/-- VI.2.15, last sentence: a topological space is a union of noetherian open subsets if and only if
its topos is locally noetherian. An open subset is noetherian if all its open subsets are compact. -/
theorem isLocallyNoetherian_opens_iff : IsLocallyNoetherian (Sheaf 𝓣 (Type u)) ↔
    ∀ x : T, ∃ U : Opens T, x ∈ U ∧ ∀ V : Opens T, V ≤ U → IsCompact (V : Set T) := by
  constructor
  · intro hE x
    obtain ⟨V, -, hxV, hV⟩ := exists_isCoherent_epsilon hE.isLocallyAlgebraic ⊤ x trivial
    exact ⟨V, hxV, (isPrenoetherian_epsilon_iff V).1 (hE.quasiCompact_le _ hV.1)⟩
  · intro h
    let p : Opens T → Prop := fun U => ∀ V : Opens T, V ≤ U → IsCompact (V : Set T)
    refine ⟨opensWith p, isSeparating_opensWith fun U x hx => ?_, ?_, opensWith_pullback ?_⟩
    · obtain ⟨V, hxV, hV⟩ := h x
      exact ⟨V ⊓ U, fun W hW => hV W (hW.trans inf_le_left), inf_le_right, hxV, hx⟩
    · rintro F ⟨U, hU, ⟨e⟩⟩
      exact ((isPrenoetherian_epsilon_iff U).2 hU).of_iso e.symm
    · exact fun U V W _ hV _ _ _ A hA => hV A (hA.trans inf_le_left)

variable (T) in
/-- VI.2.15: the conditions are equivalent: (i) the space `T` is noetherian; (ii) the topos `Top(T)`
is noetherian; (iii) the final object of `Top(T)` is noetherian; (iv) it is prenoetherian. -/
theorem isNoetherianTopos_opens_tfae : List.TFAE [NoetherianSpace T,
    IsNoetherianTopos (Sheaf 𝓣 (Type u)), IsNoetherianObject (⊤_ (Sheaf 𝓣 (Type u))),
    IsPrenoetherian (⊤_ (Sheaf 𝓣 (Type u)))] := by
  have hT : IsTerminal ((epsilon 𝓣).obj (⊤ : Opens T)) :=
    IsTerminal.isTerminalObj (epsilon 𝓣) _ isTerminalTop
  let e : ⊤_ (Sheaf 𝓣 (Type u)) ≅ (epsilon 𝓣).obj (⊤ : Opens T) := terminalIsTerminal.uniqueUpToIso hT
  have hpre : IsPrenoetherian (⊤_ (Sheaf 𝓣 (Type u))) ↔ NoetherianSpace T := by
    rw [noetherianSpace_iff_opens]
    refine ⟨fun h V => (isPrenoetherian_epsilon_iff ⊤).1 (h.of_iso e) V le_top, fun h => ?_⟩
    exact ((isPrenoetherian_epsilon_iff ⊤).2 fun V _ => h V).of_iso e.symm
  tfae_have 4 ↔ 1 := hpre
  tfae_have 2 → 4 := fun h => (isNoetherianTopos_iff_prenoetherian.1 h).2.1
  tfae_have 1 → 2 := by
    intro h
    have hc := (noetherianSpace_iff_opens T).1 h
    refine isNoetherianTopos_iff_prenoetherian.2
      ⟨isLocallyNoetherian_opens_iff.2 fun x => ⟨⊤, trivial, fun V _ => hc V⟩, hpre.2 h, ?_⟩
    refine IsQuasiSeparated.of_iso e.symm ((isQuasiSeparated_iff_of_generators
      (P := opensWith fun _ : Opens T => True)
      (isSeparating_opensWith fun U x hx => ⟨U, trivial, le_rfl, hx⟩) ?_ _).2 ?_)
    · rintro F ⟨U, -, ⟨i⟩⟩
      exact ((isQuasiCompact_epsilon_opens_iff U).2 (hc U)).of_iso i.symm
    · intro X f hX
      refine (quasiCompactArrow_iff_of_generators (P := opensWith fun _ : Opens T => True)
        (isSeparating_opensWith fun U x hx => ⟨U, trivial, le_rfl, hx⟩) ?_ f).2 fun S g hS => ?_
      · rintro F ⟨U, -, ⟨i⟩⟩
        exact ((isQuasiCompact_epsilon_opens_iff U).2 (hc U)).of_iso i.symm
      · obtain ⟨V, -, ⟨i⟩⟩ := opensWith_pullback (p := fun _ : Opens T => True)
          (fun _ _ _ _ _ _ _ _ => trivial) f g hX hS ⟨⊤, trivial, ⟨Iso.refl _⟩⟩
        exact ((isQuasiCompact_epsilon_opens_iff V).2 (hc V)).of_iso i.symm
  tfae_have 2 → 3 := fun h => (h.1.isNoetherianObject_iff _).2 h.2
  tfae_have 3 → 4 := by
    intro h
    have i : ⊤_ (Over (⊤_ (Sheaf 𝓣 (Type u)))) ≅ Over.mk (𝟙 _) :=
      terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal
    exact (isPrenoetherian_over_iff _).1
      ((isNoetherianTopos_iff_prenoetherian.1 h).2.1.of_iso i)
  tfae_finish

end Spaces

end SGA.SGA4.ExposeVI.Topos
