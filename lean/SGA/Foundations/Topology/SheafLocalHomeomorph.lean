/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.IsLocalHomeomorph
import StacksFrontier.Topology.Sheaves.Functors.Pullback.SectionsAndStalks
import StacksFrontier.Topology.Sheaves.Cohomology.SpectralSpaceLimit.PullbackAsAMorphismOfDeltaFunctors

/-!
# Inverse images of abelian sheaves along local homeomorphisms

* `TopCat.Sheaf.exists_section_of_germs`: a family of germs which is locally given by sections is
  given by a section.
* `TopCat.Sheaf.exists_pullback_section_of_germs`: the same for an inverse image `f⁻¹ F`, with germs
  of `F` at the points `f x`.
* `TopCat.Sheaf.isFlasque_of_forall_exists_nhds`: a sheaf which is flasque near every point is flasque.
* `TopCat.Sheaf.isFlasque_pullback`: the inverse image of a flasque sheaf along a local homeomorphism
  is flasque.
-/

open CategoryTheory Limits Opposite TopologicalSpace TopCat

universe u

namespace TopCat.Sheaf

variable {X Y : TopCat.{u}}

/-- A family of germs which is locally given by sections is given by a section. -/
theorem exists_section_of_germs (F : X.Sheaf AddCommGrpCat.{u}) (V : Opens X)
    (g : ∀ x : X, x ∈ V → F.presheaf.stalk x)
    (hg : ∀ x ∈ V, ∃ (W : Opens X) (_ : x ∈ W) (hWV : W ≤ V) (s : F.presheaf.obj (op W)),
      ∀ x' (hx' : x' ∈ W), F.presheaf.germ W x' hx' s = g x' (hWV hx')) :
    ∃ t : F.presheaf.obj (op V), ∀ x (hx : x ∈ V), F.presheaf.germ V x hx t = g x hx := by
  choose W hxW hWV s hs using fun x : V => hg x.1 x.2
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' (fun x : V => W x) V (fun x => homOfLE (hWV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s (fun i j => by
      refine TopCat.Presheaf.section_ext F _ _ _ fun x hx => ?_
      have h1 := F.presheaf.germ_res_apply (Opens.infLELeft (W i) (W j)) x hx (s i)
      have h2 := F.presheaf.germ_res_apply (Opens.infLERight (W i) (W j)) x hx (s j)
      exact (h1.trans (hs i x hx.1)).trans (h2.trans (hs j x hx.2)).symm)
  refine ⟨t, fun x hx => ?_⟩
  have h1 := F.presheaf.germ_res_apply (homOfLE (hWV ⟨x, hx⟩)) x (hxW ⟨x, hx⟩) t
  exact (h1.symm.trans (congrArg _ (ht ⟨x, hx⟩))).trans (hs ⟨x, hx⟩ x (hxW ⟨x, hx⟩))

/-- A family of germs of `F` at the points `f x`, locally given by sections of `F`, gives a section of
the inverse image `f⁻¹ F`. -/
theorem exists_pullback_section_of_germs (f : X ⟶ Y) (F : Y.Sheaf AddCommGrpCat.{u}) (V : Opens X)
    (g : ∀ x : X, x ∈ V → F.presheaf.stalk (f x))
    (hg : ∀ x ∈ V, ∃ (W : Opens X) (_ : x ∈ W) (hWV : W ≤ V) (U : Opens Y)
      (hWU : W ≤ (Opens.map f).obj U) (s : F.presheaf.obj (op U)),
      ∀ x' (hx' : x' ∈ W), F.presheaf.germ U (f x') (hWU hx') s = g x' (hWV hx')) :
    ∃ t : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.obj (op V),
      ∀ x (hx : x ∈ V), ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.germ V x hx t =
        Stacks.Topology.ambientStalkHom f F x (g x hx) := by
  refine exists_section_of_germs _ V _ fun x hx => ?_
  obtain ⟨W, hxW, hWV, U, hWU, s, hs⟩ := hg x hx
  refine ⟨W, hxW, hWV, Stacks.Topology.ambientSection f F hWU s, fun x' hx' => ?_⟩
  rw [Stacks.Topology.germ_ambientSection f F hWU x' hx' s]
  exact congrArg _ (hs x' hx')

/-- A sheaf which is flasque near every point is flasque (by Zorn's lemma). -/
theorem isFlasque_of_forall_exists_nhds (F : X.Sheaf AddCommGrpCat.{u})
    (h : ∀ x : X, ∃ N : Opens X, x ∈ N ∧ ∀ (W : Opens X) (hW : W ≤ N),
      Function.Surjective (F.presheaf.map (homOfLE hW).op)) :
    TopCat.Sheaf.IsFlasque F := by
  refine ⟨fun {U V} i => (AddCommGrpCat.epi_iff_surjective _).2 fun t => ?_⟩
  obtain ⟨U⟩ := U
  obtain ⟨V⟩ := V
  have hVU : V ≤ U := i.unop.le
  let P := {p : Σ W : Opens X, F.presheaf.obj (op W) //
    p.1 ≤ U ∧ ∃ hV : V ≤ p.1, F.presheaf.map (homOfLE hV).op p.2 = t}
  let r : P → P → Prop := fun p q => ∃ hpq : p.1.1 ≤ q.1.1, F.presheaf.map (homOfLE hpq).op q.1.2 = p.1.2
  have htrans : ∀ {a b c : P}, r a b → r b c → r a c := by
    rintro a b c ⟨hab, h1⟩ ⟨hbc, h2⟩
    refine ⟨hab.trans hbc, ?_⟩
    rw [← h1, ← h2, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
    rfl
  have hrefl : Std.Refl r := ⟨fun p => ⟨le_rfl, by
    have : (homOfLE (le_refl p.1.1)).op = 𝟙 (op p.1.1) := rfl
    rw [this, F.presheaf.map_id]; rfl⟩⟩
  have hne : Nonempty P := ⟨⟨⟨V, t⟩, hVU, le_rfl, by
    have : (homOfLE (le_refl V)).op = 𝟙 (op V) := rfl
    rw [this, F.presheaf.map_id]; rfl⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded (r := r) (fun c hc hcn => by
    obtain ⟨p₀, hp₀⟩ := hcn
    obtain ⟨s, hs, -⟩ := F.existsUnique_gluing (fun p : c => p.1.1.1) (fun p => p.1.1.2) (fun p q => by
      obtain hpq | hpq := hc.total p.2 q.2 |>.imp id id
      · obtain ⟨hle, he⟩ := hpq
        change F.presheaf.map _ p.1.1.2 = F.presheaf.map _ q.1.1.2
        rw [← he, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        rfl
      · obtain ⟨hle, he⟩ := hpq
        change F.presheaf.map _ p.1.1.2 = F.presheaf.map _ q.1.1.2
        rw [← he, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        rfl)
    have hle : ∀ p : c, p.1.1.1 ≤ iSup fun p : c => p.1.1.1 := fun p => le_iSup (fun p : c => p.1.1.1) p
    obtain ⟨hp₀U, hVp₀, hp₀t⟩ := p₀.2
    refine ⟨⟨⟨iSup fun p : c => p.1.1.1, s⟩, iSup_le fun p => p.1.2.1,
      hVp₀.trans (hle ⟨p₀, hp₀⟩), ?_⟩, fun p hp => ⟨hle ⟨p, hp⟩, hs ⟨p, hp⟩⟩⟩
    refine Eq.trans ?_ hp₀t
    refine Eq.trans ?_ (congrArg _ (hs ⟨p₀, hp₀⟩))
    rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
    rfl) htrans
  obtain ⟨⟨W, s⟩, hWU, hVW, hst⟩ := m
  have hW : W = U := by
    refine le_antisymm hWU fun x hx => ?_
    obtain ⟨N, hxN, hN⟩ := h x
    obtain ⟨s', hs'⟩ := hN (W ⊓ N) inf_le_right (F.presheaf.map (homOfLE inf_le_left).op s)
    let U' : Bool → Opens X := fun b => if b then W else N ⊓ U
    let sf : ∀ b, F.presheaf.obj (op (U' b)) := fun b => by
      cases b
      · exact F.presheaf.map (homOfLE (inf_le_left : N ⊓ U ≤ N)).op s'
      · exact s
    have hWN : ∀ {W' : Opens X} (h1 : W' ≤ W) (h2 : W' ≤ N),
        F.presheaf.map (homOfLE h1).op s = F.presheaf.map (homOfLE h2).op s' := by
      intro W' h1 h2
      have := congrArg (F.presheaf.map (homOfLE (le_inf h1 h2)).op) hs'
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp,
        ← F.presheaf.map_comp] at this
      exact this.symm
    obtain ⟨g, hg, -⟩ := F.existsUnique_gluing U' sf (by
      rintro (_ | _) (_ | _)
      · rfl
      · change F.presheaf.map _ (F.presheaf.map _ s') = F.presheaf.map _ s
        rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        exact (hWN (W' := (N ⊓ U) ⊓ W) inf_le_right (inf_le_left.trans inf_le_left)).symm
      · change F.presheaf.map _ s = F.presheaf.map _ (F.presheaf.map _ s')
        rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        exact hWN (W' := W ⊓ (N ⊓ U)) inf_le_left (inf_le_right.trans inf_le_left)
      · rfl)
    have hU' : ∀ b, U' b ≤ iSup U' := le_iSup U'
    have hWg : F.presheaf.map (homOfLE (hU' true)).op g = s := hg true
    have hr : r ⟨⟨W, s⟩, hWU, hVW, hst⟩ ⟨⟨iSup U', g⟩, iSup_le (by
        rintro (_ | _)
        · exact inf_le_right
        · exact hWU), hVW.trans (hU' true), by
          rw [← hst, ← hWg, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
          rfl⟩ := ⟨hU' true, hWg⟩
    obtain ⟨hle, -⟩ := hm _ hr
    exact hle (hU' false ⟨hxN, hx⟩)
  subst hW
  exact ⟨s, hst⟩

/-- A section of `f⁻¹ F` over an open subset `W` on which the open map `f` is injective comes from a section
of `F` over `f(W)`. -/
theorem exists_ambientSection_eq (f : X ⟶ Y) (hf : IsOpenMap f) (F : Y.Sheaf AddCommGrpCat.{u})
    (W : Opens X) (hinj : Set.InjOn f W) (V : Opens Y) (hV : (V : Set Y) = f '' W)
    (hWV : W ≤ (Opens.map f).obj V)
    (t : ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.obj (op W)) :
    ∃ s : F.presheaf.obj (op V), Stacks.Topology.ambientSection f F hWV s = t := by
  let G := (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F
  have hloc : ∀ a : W, ∃ (Wa : Opens X) (_ : a.1 ∈ Wa) (_ : Wa ≤ W) (U : Opens Y)
      (hWU : Wa ≤ (Opens.map f).obj U) (s : F.presheaf.obj (op U)),
      ∀ x' (hx' : x' ∈ Wa) (hx'W : x' ∈ W), Stacks.Topology.ambientStalkHom f F x'
        (F.presheaf.germ U (f x') (hWU hx') s) = G.presheaf.germ W x' hx'W t := by
    rintro ⟨a, ha⟩
    obtain ⟨U, hU, s, hs⟩ :=
      Stacks.Topology.exists_ambientSection_germ f F a (G.presheaf.germ W a ha t)
    rw [← Stacks.Topology.germ_ambientSection f F (le_refl ((Opens.map f).obj U)) a hU s] at hs
    obtain ⟨Wa, haWa, i₁, i₂, hres⟩ := G.presheaf.germ_eq a hU ha _ _ hs
    refine ⟨Wa, haWa, i₂.le, U, i₁.le, s, fun x' hx' hx'W => ?_⟩
    rw [← Stacks.Topology.germ_ambientSection f F (le_refl ((Opens.map f).obj U)) x' (i₁.le hx') s]
    have h1 := G.presheaf.germ_res_apply i₁ x' hx'
      (Stacks.Topology.ambientSection f F (le_refl ((Opens.map f).obj U)) s)
    have h2 := G.presheaf.germ_res_apply i₂ x' hx' t
    exact h1.symm.trans ((congrArg _ hres).trans h2)
  choose Wa haWa hWaW U hWU s hs using hloc
  let V' : W → Opens Y := fun a => ⟨f '' Wa a, hf _ (Wa a).2⟩
  have hV'U : ∀ a, V' a ≤ U a := by
    rintro a _ ⟨b, hb, rfl⟩
    exact hWU a hb
  have hV'V : ∀ a, V' a ≤ V := fun a => by
    rintro _ ⟨b, hb, rfl⟩
    exact hWV (hWaW a hb)
  obtain ⟨s', hs', -⟩ := F.existsUnique_gluing' V' V (fun a => homOfLE (hV'V a))
    (by
      intro y hy
      have hy' : y ∈ f '' W := hV ▸ hy
      obtain ⟨a, ha, rfl⟩ := hy'
      exact Opens.mem_iSup.2 ⟨⟨a, ha⟩, a, haWa _, rfl⟩)
    (fun a => F.presheaf.map (homOfLE (hV'U a)).op (s a)) (fun a b => by
      refine TopCat.Presheaf.section_ext F _ _ _ ?_
      rintro y ⟨⟨c, hc, rfl⟩, ⟨d, hd, hdc⟩⟩
      obtain rfl : d = c := hinj (hWaW b hd) (hWaW a hc) hdc
      have hmem : f d ∈ V' a ⊓ V' b := ⟨⟨d, hc, rfl⟩, ⟨d, hd, rfl⟩⟩
      have h1 := F.presheaf.germ_res_apply (Opens.infLELeft (V' a) (V' b)) (f d) hmem
        (F.presheaf.map (homOfLE (hV'U a)).op (s a))
      have h2 := F.presheaf.germ_res_apply (Opens.infLERight (V' a) (V' b)) (f d) hmem
        (F.presheaf.map (homOfLE (hV'U b)).op (s b))
      have h3 := F.presheaf.germ_res_apply (homOfLE (hV'U a)) (f d) hmem.1 (s a)
      have h4 := F.presheaf.germ_res_apply (homOfLE (hV'U b)) (f d) hmem.2 (s b)
      refine (h1.trans h3).trans (Eq.trans ?_ (h2.trans h4).symm)
      exact Stacks.Topology.ambientStalkHom_injective f F d
        ((hs a d hc (hWaW a hc)).trans (hs b d hd (hWaW a hc)).symm))
  refine ⟨s', ?_⟩
  refine TopCat.Presheaf.section_ext G _ _ _ fun x' hx' => ?_
  refine (Stacks.Topology.germ_ambientSection f F hWV x' hx' s').trans ?_
  refine Eq.trans (congrArg _ ?_) (hs ⟨x', hx'⟩ x' (haWa _) hx')
  have hxV' : f x' ∈ V' ⟨x', hx'⟩ := ⟨x', haWa _, rfl⟩
  have h3 := F.presheaf.germ_res_apply (homOfLE (hV'V ⟨x', hx'⟩)) (f x') hxV' s'
  have h4 := F.presheaf.germ_res_apply (homOfLE (hV'U ⟨x', hx'⟩)) (f x') hxV' (s ⟨x', hx'⟩)
  exact h3.symm.trans ((congrArg _ (hs' ⟨x', hx'⟩)).trans h4)

/-- Two sections of `F` over the image of `W` which give the same section of `f⁻¹ F` over `W` are equal. -/
theorem ambientSection_injective (f : X ⟶ Y) (F : Y.Sheaf AddCommGrpCat.{u})
    (W : Opens X) (V : Opens Y) (hV : (V : Set Y) ⊆ f '' W) (hWV : W ≤ (Opens.map f).obj V) :
    Function.Injective (Stacks.Topology.ambientSection f F hWV) := by
  intro s s' hs
  refine TopCat.Presheaf.section_ext F _ _ _ fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := hV hy
  apply Stacks.Topology.ambientStalkHom_injective f F a
  rw [← Stacks.Topology.germ_ambientSection f F hWV a ha s,
    ← Stacks.Topology.germ_ambientSection f F hWV a ha s', hs]

/-- The inverse image of a flasque sheaf along a local homeomorphism is flasque. -/
theorem isFlasque_pullback (f : X ⟶ Y) (hf : IsLocalHomeomorph f) (F : Y.Sheaf AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F) := by
  refine isFlasque_of_forall_exists_nhds _ fun x => ?_
  obtain ⟨e, hxe, he⟩ := hf x
  refine ⟨⟨e.source, e.open_source⟩, hxe, fun W hW t => ?_⟩
  let G := (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F
  have hinj : Set.InjOn f W := fun a ha b hb hab =>
    e.injOn (hW ha) (hW hb) (by rw [← he]; exact hab)
  let V : Opens Y := ⟨f '' W, hf.isOpenMap _ W.2⟩
  have hWV : W ≤ (Opens.map f).obj V := fun a ha => ⟨a, ha, rfl⟩
  obtain ⟨s', hs'⟩ := exists_ambientSection_eq f hf.isOpenMap F W hinj V rfl hWV t
  obtain ⟨s'', hs''⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    (‹TopCat.Sheaf.IsFlasque F›.epi (homOfLE (le_top : V ≤ ⊤)).op) s'
  refine ⟨Stacks.Topology.ambientSection f F (U := ⊤) (fun _ _ => True.intro) s'', ?_⟩
  refine TopCat.Presheaf.section_ext G _ _ _ fun x' hx' => ?_
  have h1 := G.presheaf.germ_res_apply (homOfLE hW) x' hx'
    (Stacks.Topology.ambientSection f F (U := ⊤) (fun _ _ => True.intro) s'')
  refine h1.trans ((Stacks.Topology.germ_ambientSection f F (U := ⊤) _ x' (hW hx') s'').trans ?_)
  rw [← hs']
  refine Eq.trans (congrArg _ ?_) (Stacks.Topology.germ_ambientSection f F hWV x' hx' s').symm
  have h2 := F.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) (f x') (hWV hx') s''
  exact h2.symm.trans (congrArg _ hs'')

end TopCat.Sheaf
