/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.UniverseChange.LocallyRingedSpace
import Mathlib.AlgebraicGeometry.Spec

/-!
# Spectra of rings in two universes

A ring homomorphism `f : R →+* S` between rings in two universes gives a morphism
`Spec S → Spec R` in the sense of `AlgebraicGeometry.UniverseHom`, functorially
(`UniverseHom.spec`). So a ring isomorphism gives an isomorphism of spectra (`UniverseIso.spec`).
-/

open CategoryTheory TopologicalSpace Opposite

universe u v w

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry

section Localizations

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]
  (f : R →+* S) (g : S →+* T)

/-- The homomorphism of local rings given by `f : R →+* S` at a prime ideal of `S`. -/
noncomputable def localizationsMap (y : PrimeSpectrum S) :
    LocalizedModule (y.comap f).asIdeal.primeCompl R →+* LocalizedModule y.asIdeal.primeCompl S :=
  (Localization.localRingHom (y.comap f).asIdeal y.asIdeal f rfl :
    Localization (y.comap f).asIdeal.primeCompl →+* Localization y.asIdeal.primeCompl)

lemma localizationsMap_mk (y : PrimeSpectrum S) (a : R) (b : (y.comap f).asIdeal.primeCompl) :
    localizationsMap f y (.mk a b) = .mk (f a) ⟨f b.1, b.2⟩ := by
  change Localization.localRingHom _ _ _ _ (Localization.mk _ _) = Localization.mk _ _
  simp [Localization.mk_eq_mk']

lemma localizationsMap_comp (p : PrimeSpectrum T)
    (z : LocalizedModule (PrimeSpectrum.comap (g.comp f) p).asIdeal.primeCompl R) :
    localizationsMap g p (localizationsMap f (PrimeSpectrum.comap g p) z) =
      localizationsMap (g.comp f) p z := by
  induction z using LocalizedModule.induction_on with | h a b =>
  refine (congrArg (localizationsMap g p)
    (localizationsMap_mk f (PrimeSpectrum.comap g p) a b)).trans ?_
  exact (localizationsMap_mk g p _ _).trans (localizationsMap_mk (g.comp f) p a b).symm

lemma localizationsMap_id (p : PrimeSpectrum R) (z : LocalizedModule p.asIdeal.primeCompl R) :
    localizationsMap (RingHom.id R) p z = z := by
  induction z using LocalizedModule.induction_on with | h a b =>
  exact localizationsMap_mk (RingHom.id R) p a b

end Localizations

namespace UniverseHom

variable {R : CommRingCat.{u}} {S : CommRingCat.{v}} {T : CommRingCat.{w}}

/-- The map on sections of the structure sheaf given by `f : R →+* S`. -/
noncomputable def specApp (f : R →+* S) (U : Opens (PrimeSpectrum.Top R))
    (V : Opens (PrimeSpectrum.Top S)) (h : ∀ y ∈ V, PrimeSpectrum.comap f y ∈ U) :
    (Spec.structureSheaf R).1.obj (op U) →+* (Spec.structureSheaf S).1.obj (op V) where
  toFun s := ⟨fun y ↦ localizationsMap f y.1 (s.1 ⟨_, h y.1 y.2⟩), by
    rintro ⟨p, hpV⟩
    obtain ⟨W, m, iWU, a, b, h_frac⟩ := s.2 ⟨PrimeSpectrum.comap f p, h p hpV⟩
    refine ⟨⟨_, (PrimeSpectrum.continuous_comap f).isOpen_preimage _ W.2⟩ ⊓ V,
      ⟨m, hpV⟩, Opens.infLERight _ _, f a, f b, ?_⟩
    rintro ⟨q, ⟨hqW, hqV⟩⟩
    obtain ⟨hs, H⟩ := h_frac ⟨PrimeSpectrum.comap f q, hqW⟩
    refine ⟨hs, ?_⟩
    change localizationsMap f q _ = _
    refine (congrArg (localizationsMap f q) H).trans ?_
    exact localizationsMap_mk f q a ⟨b, hs⟩⟩
  map_one' := Subtype.ext <| funext fun _ ↦ map_one (localizationsMap f _)
  map_mul' r s := Subtype.ext <| funext fun _ ↦ map_mul (localizationsMap f _) _ _
  map_add' r s := Subtype.ext <| funext fun _ ↦ map_add (localizationsMap f _) _ _
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero (localizationsMap f _)

lemma specApp_apply (f : R →+* S) (U : Opens (PrimeSpectrum.Top R))
    (V : Opens (PrimeSpectrum.Top S)) (h : ∀ y ∈ V, PrimeSpectrum.comap f y ∈ U)
    (s : (Spec.structureSheaf R).1.obj (op U)) (y : V) :
    (specApp f U V h s).1 y = localizationsMap f y.1 (s.1 ⟨_, h y.1 y.2⟩) := rfl

/-- The morphism `Spec S → Spec R` given by a ring homomorphism `R →+* S`, in two universes. -/
noncomputable def spec (f : R →+* S) :
    UniverseHom (Spec.locallyRingedSpaceObj S) (Spec.locallyRingedSpaceObj R) where
  base := ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩
  app U W h := specApp f U W h
  naturality h h' hU hW s := rfl
  exists_isUnit {U W} h s x hx hs := by
    obtain ⟨g, hxg, i, a, ha⟩ := StructureSheaf.exists_const U s (PrimeSpectrum.comap f x) (h x hx)
    -- `a` does not vanish at the image of `x`
    have hax : a ∉ (PrimeSpectrum.comap f x).asIdeal := by
      let ev : (Spec.structureSheaf S).1.obj (op W) →+* LocalizedModule x.asIdeal.primeCompl S :=
        { toFun t := t.1 ⟨x, hx⟩
          map_one' := rfl
          map_mul' _ _ := rfl
          map_add' _ _ := rfl
          map_zero' := rfl }
      have h₁ : IsUnit (localizationsMap f x (s.1 ⟨_, h x hx⟩)) := hs.map ev
      have h₂ : s.1 ⟨_, h x hx⟩ = LocalizedModule.mk a ⟨g, hxg⟩ :=
        (congrArg (fun t ↦ t.1 ⟨PrimeSpectrum.comap f x, hxg⟩) ha).symm
      rw [h₂] at h₁
      have h₃ : IsUnit (Localization.mk a (⟨g, hxg⟩ :
          (PrimeSpectrum.comap f x).asIdeal.primeCompl)) :=
        (Localization.isLocalHom_localRingHom (PrimeSpectrum.comap f x).asIdeal x.asIdeal f
          rfl).map_nonunit _ h₁
      rw [Localization.mk_eq_mk'] at h₃
      exact (IsLocalization.AtPrime.isUnit_mk'_iff _
        (PrimeSpectrum.comap f x).asIdeal a ⟨g, hxg⟩).mp h₃
    let V : Opens (PrimeSpectrum.Top R) := PrimeSpectrum.basicOpen g ⊓ PrimeSpectrum.basicOpen a
    have hV : V ≤ U := inf_le_left.trans i
    refine ⟨V, hV, ⟨hxg, hax⟩, ?_⟩
    let t : (Spec.structureSheaf R).1.obj (op V) := StructureSheaf.const g a V inf_le_right
    refine IsUnit.of_mul_eq_one t (Subtype.ext (funext fun y ↦ ?_))
    have h₂ : s.1 ⟨y.1, hV y.2⟩ = LocalizedModule.mk a ⟨g, y.2.1⟩ :=
      (congrArg (fun t ↦ t.1 ⟨y.1, y.2.1⟩) ha).symm
    change s.1 ⟨y.1, hV y.2⟩ * LocalizedModule.mk g ⟨a, y.2.2⟩ =
      (1 : LocalizedModule y.1.asIdeal.primeCompl R)
    rw [h₂, LocalizedModule.mk_mul_mk]
    have h₃ (S : Submonoid R) (c d : S) :
        (LocalizedModule.mk (c.1 * d.1) (d * c) : LocalizedModule S R) = 1 := by
      have : (1 : LocalizedModule S R) = LocalizedModule.mk 1 1 :=
        OreLocalization.one_def
      rw [this]
      exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def, mul_comm]⟩
    exact h₃ y.1.asIdeal.primeCompl ⟨a, y.2.2⟩ ⟨g, y.2.1⟩

@[simp]
lemma spec_base (f : R →+* S) (x : PrimeSpectrum S) :
    (spec f).base x = PrimeSpectrum.comap f x := rfl

lemma spec_comp (f : R →+* S) (g : S →+* T) :
    (spec g).comp (spec f) = spec (g.comp f) := by
  refine UniverseHom.ext (fun x ↦ rfl) fun U W hf hg s ↦ Subtype.ext (funext fun y ↦ ?_)
  exact localizationsMap_comp f g y.1 (s.1 ⟨_, hf y.1 y.2⟩)

lemma spec_id : spec (RingHom.id R) = UniverseHom.id _ := by
  refine UniverseHom.ext (fun x ↦ rfl) fun U W hf hg s ↦ Subtype.ext (funext fun y ↦ ?_)
  exact localizationsMap_id y.1 (s.1 ⟨_, hf y.1 y.2⟩)

/-- In one universe, `spec f` is the usual morphism of spectra. -/
lemma ofHom_locallyRingedSpaceMap {R S : CommRingCat.{u}} (f : R ⟶ S) :
    ofHom (Spec.locallyRingedSpaceMap f) = spec f.hom := by
  refine UniverseHom.ext (fun x ↦ rfl) fun U W hf hg s ↦ Subtype.ext (funext fun y ↦ ?_)
  rw [ofHom_app]
  have hy : PrimeSpectrum.comap f.hom y.1 ∈ U := hg y.1 y.2
  exact StructureSheaf.comap_apply f.hom U ((Opens.map (Spec.topMap f)).obj U) (fun _ h ↦ h) s
    ⟨y.1, hy⟩

end UniverseHom

/-- An isomorphism of rings in two universes gives an isomorphism of spectra. -/
@[simps]
noncomputable def UniverseIso.spec {R : CommRingCat.{u}} {S : CommRingCat.{v}} (e : R ≃+* S) :
    UniverseIso (Spec.locallyRingedSpaceObj S) (Spec.locallyRingedSpaceObj R) where
  hom := UniverseHom.spec (e : R →+* S)
  inv := UniverseHom.spec (e.symm : S →+* R)
  hom_inv := by
    rw [UniverseHom.spec_comp, ← UniverseHom.spec_id]
    congr 1
    ext x
    simp
  inv_hom := by
    rw [UniverseHom.spec_comp, ← UniverseHom.spec_id]
    congr 1
    ext x
    simp

end AlgebraicGeometry
