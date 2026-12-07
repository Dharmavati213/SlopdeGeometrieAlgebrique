/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subterminal
import SGA.Foundations.Etale.Representable

/-!
# SGA 4, Exposé VIII, 6.1: the opens of the étale topos of `X` are the open sets of `X`

An open of a topos is a subobject of its final object. For an open set `U` of `X`, the sheaf
represented by `U` is an open of the étale topos. SGA says that this gives an isomorphism of ordered
sets. Here:

* `isSubterminal_etaleYoneda_opens`: the sheaf represented by `U` is a subobject of the final one.
* `nonempty_etaleYoneda_opens_hom_iff`: `U ⊆ V` if and only if there is a map from the sheaf of `U`
  to the sheaf of `V`.
* `existsUnique_opens_iso`: every open of the étale topos is the sheaf of exactly one `U`.
* `opensOrderIso`: the isomorphism of ordered sets.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace SGA.SGA4.ExposeVIII

variable {X : Scheme.{u}}

/-- An open set of `X` as an étale `X`-scheme. -/
noncomputable def opensEtale (U : X.Opens) : X.Etale := Scheme.Etale.mk U.ι

/-- The sheaf on the étale site represented by an open set. -/
noncomputable abbrev opensSheaf (U : X.Opens) : Sheaf X.smallEtaleTopology (Type u) :=
  (etaleYoneda X).obj (opensEtale U)

/-- The image in `X` of an étale `X`-scheme. -/
def etaleRange (W : X.Etale) : Set X := Set.range (W.hom : W.left ⟶ X)

theorem etaleRange_subset {V W : X.Etale} (f : V ⟶ W) : etaleRange V ⊆ etaleRange W := by
  have h : f.left ≫ (W.hom : W.left ⟶ X) = V.hom := MorphismProperty.Over.w f
  rintro _ ⟨v, rfl⟩
  refine ⟨f.left v, ?_⟩
  rw [← h]
  rfl

theorem subsingleton_hom_opensEtale (U : X.Opens) (W : X.Etale) :
    Subsingleton (W ⟶ opensEtale U) := by
  refine ⟨fun a b => MorphismProperty.Over.Hom.ext ?_⟩
  have ha : a.left ≫ U.ι = W.hom := MorphismProperty.Over.w a
  have hb : b.left ≫ U.ι = W.hom := MorphismProperty.Over.w b
  exact (cancel_mono U.ι).1 (ha.trans hb.symm)

theorem nonempty_hom_opensEtale_iff (U : X.Opens) (W : X.Etale) :
    Nonempty (W ⟶ opensEtale U) ↔ etaleRange W ⊆ (U : Set X) := by
  constructor
  · rintro ⟨c⟩
    refine (etaleRange_subset c).trans ?_
    change Set.range U.ι ⊆ _
    rw [Opens.range_ι]
  · intro h
    let g : W.left ⟶ X := W.hom
    have h' : Set.range g ⊆ Set.range U.ι := by
      rw [Opens.range_ι]
      exact h
    let l : W.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι g h'
    have hl : l ≫ U.ι = g := IsOpenImmersion.lift_fac U.ι g h'
    exact ⟨MorphismProperty.Over.homMk l hl⟩

/-- The fibre product of two étale `X`-schemes. -/
noncomputable def etaleProd (V W : X.Etale) : X.Etale :=
  Scheme.Etale.mk (pullback.fst (V.hom : V.left ⟶ X) (W.hom : W.left ⟶ X) ≫ V.hom)

noncomputable def etaleProdFst (V W : X.Etale) : etaleProd V W ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst (V.hom : V.left ⟶ X) (W.hom : W.left ⟶ X)) rfl

noncomputable def etaleProdSnd (V W : X.Etale) : etaleProd V W ⟶ W :=
  MorphismProperty.Over.homMk (pullback.snd (V.hom : V.left ⟶ X) (W.hom : W.left ⟶ X))
    pullback.condition.symm

variable (F : Sheaf X.smallEtaleTopology (Type u))

/-- The points of `X` in the image of an étale scheme on which `F` has a section. -/
def supportOpen : X.Opens where
  carrier := ⋃ (W : X.Etale) (_ : Nonempty (F.obj.obj (op W))), etaleRange W
  is_open' := isOpen_iUnion fun W => isOpen_iUnion fun _ =>
    (W.hom : W.left ⟶ X).isOpenMap.isOpen_range

theorem mem_supportOpen {x : X} :
    x ∈ supportOpen F ↔ ∃ W : X.Etale, Nonempty (F.obj.obj (op W)) ∧ x ∈ etaleRange W := by
  change x ∈ ⋃ (W : X.Etale) (_ : Nonempty (F.obj.obj (op W))), etaleRange W ↔ _
  simp only [Set.mem_iUnion, exists_prop]

/-- If `F` has at most one section on each étale scheme, then `F` has a section on `W` if and only
if the image of `W` is in `supportOpen F`. -/
theorem nonempty_iff_etaleRange_subset (hF : ∀ W, Subsingleton (F.obj.obj W)) (W : X.Etale) :
    Nonempty (F.obj.obj (op W)) ↔ etaleRange W ⊆ (supportOpen F : Set X) := by
  constructor
  · intro hW x hx
    exact (mem_supportOpen F).2 ⟨W, hW, hx⟩
  · intro h
    have hcov : ∀ w : W.left, ∃ V : X.Etale, Nonempty (F.obj.obj (op V)) ∧
        (W.hom : W.left ⟶ X) w ∈ etaleRange V := fun w => (mem_supportOpen F).1 (h ⟨w, rfl⟩)
    choose V hV hw using hcov
    -- the schemes `W ×_X V w` cover `W`, and `F` has a section on them
    have hf : Sieve.ofArrows (fun w => etaleProd W (V w)) (fun w => etaleProdFst W (V w)) ∈
        X.smallEtaleTopology W := by
      rw [ofArrows_mem_smallEtaleTopology_iff]
      refine Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 ⟨w, ?_⟩
      obtain ⟨v, hv⟩ := hw w
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback w v hv.symm
      exact ⟨z, hz⟩
    have hsec : ∀ ⦃Z : X.Etale⦄ (g : Z ⟶ W),
        Sieve.ofArrows (fun w => etaleProd W (V w)) (fun w => etaleProdFst W (V w)) g →
          Nonempty (F.obj.obj (op Z)) := by
      rintro Z _ ⟨_, a, _, ⟨w⟩, rfl⟩
      exact ⟨F.obj.map a.op (F.obj.map (etaleProdSnd W (V w)).op (hV w).some)⟩
    have hsheaf := (isSheaf_iff_isSheaf_of_type _ _).1 F.property _ hf
    obtain ⟨t, -⟩ := hsheaf (fun Z g hg => (hsec g hg).some) fun _ _ _ _ _ _ _ _ _ _ =>
      (hF _).elim _ _
    exact ⟨t⟩

/-- Two sheaves with at most one section on each étale scheme are isomorphic if they have sections
on the same étale schemes. -/
noncomputable def isoOfNonemptyIff {G : Sheaf X.smallEtaleTopology (Type u)}
    (hF : ∀ W, Subsingleton (F.obj.obj W)) (hG : ∀ W, Subsingleton (G.obj.obj W))
    (h : ∀ W, Nonempty (F.obj.obj W) ↔ Nonempty (G.obj.obj W)) : F ≅ G where
  hom := ⟨{ app := fun W => TypeCat.ofHom fun x => ((h W).1 ⟨x⟩).some
            naturality := fun _ W _ => by ext; exact (hG W).elim _ _ }⟩
  inv := ⟨{ app := fun W => TypeCat.ofHom fun x => ((h W).2 ⟨x⟩).some
            naturality := fun _ W _ => by ext; exact (hF W).elim _ _ }⟩
  hom_inv_id := by
    apply Sheaf.hom_ext
    ext W x
    exact (hF W).elim _ _
  inv_hom_id := by
    apply Sheaf.hom_ext
    ext W x
    exact (hG W).elim _ _

/-- VIII.6.1, first part: the sheaf of an open set `U` is an open of the étale topos: it has at most
one section on each étale scheme `W`, and it has one if and only if the image of `W` is in `U`. -/
theorem subsingleton_opensSheaf (U : X.Opens) (W : X.Etaleᵒᵖ) :
    Subsingleton ((opensSheaf U).obj.obj W) :=
  subsingleton_hom_opensEtale U W.unop

theorem nonempty_opensSheaf_iff (U : X.Opens) (W : X.Etale) :
    Nonempty ((opensSheaf U).obj.obj (op W)) ↔ etaleRange W ⊆ (U : Set X) :=
  nonempty_hom_opensEtale_iff U W

/-- VIII.6.1: there is a map from the sheaf of `U` to the sheaf of `V` if and only if `U ⊆ V`. -/
theorem nonempty_opensSheaf_hom_iff (U V : X.Opens) :
    Nonempty (opensSheaf U ⟶ opensSheaf V) ↔ U ≤ V := by
  constructor
  · rintro ⟨f⟩
    have h := (nonempty_hom_opensEtale_iff V (opensEtale U)).1
      ⟨(etaleYonedaFullyFaithful X).preimage f⟩
    have h1 : etaleRange (opensEtale U) = (U : Set X) := Opens.range_ι U
    rw [h1] at h
    exact h
  · intro h
    have h1 : etaleRange (opensEtale U) = (U : Set X) := Opens.range_ι U
    obtain ⟨f⟩ := (nonempty_hom_opensEtale_iff V (opensEtale U)).2 (by rw [h1]; exact h)
    exact ⟨(etaleYoneda X).map f⟩

/-- VIII.6.1, main part: every open of the étale topos of `X` (a sheaf with at most one section on
each étale scheme) is the sheaf of exactly one open set of `X`. -/
theorem existsUnique_opens_iso (hF : ∀ W, Subsingleton (F.obj.obj W)) :
    ∃! U : X.Opens, Nonempty (F ≅ opensSheaf U) := by
  refine ⟨supportOpen F, ⟨isoOfNonemptyIff F hF (subsingleton_opensSheaf _) fun W => ?_⟩, ?_⟩
  · exact (nonempty_iff_etaleRange_subset F hF W.unop).trans
      (nonempty_opensSheaf_iff (supportOpen F) W.unop).symm
  · rintro V ⟨e⟩
    let e' : F ≅ opensSheaf (supportOpen F) :=
      isoOfNonemptyIff F hF (subsingleton_opensSheaf _) fun W =>
        (nonempty_iff_etaleRange_subset F hF W.unop).trans
          (nonempty_opensSheaf_iff (supportOpen F) W.unop).symm
    exact le_antisymm ((nonempty_opensSheaf_hom_iff _ _).1 ⟨e.inv ≫ e'.hom⟩)
      ((nonempty_opensSheaf_hom_iff _ _).1 ⟨e'.inv ≫ e.hom⟩)

/-- "At most one section on each étale scheme" says that `F` is a subobject of the final sheaf. -/
theorem isSubterminal_iff : IsSubterminal F ↔ ∀ W, Subsingleton (F.obj.obj W) := by
  constructor
  · intro h W
    refine ⟨fun a b => ?_⟩
    have h1 := h ((X.smallEtaleTopology.yonedaEquiv (X := W.unop) (F := F)).symm a)
      ((X.smallEtaleTopology.yonedaEquiv (X := W.unop) (F := F)).symm b)
    exact (X.smallEtaleTopology.yonedaEquiv (X := W.unop) (F := F)).symm.injective h1
  · intro h Z f g
    apply Sheaf.hom_ext
    ext W x
    exact (h W).elim _ _

instance mono_opensSheaf (U : X.Opens) : Mono (terminal.from (opensSheaf U)) :=
  ((isSubterminal_iff _).2 (subsingleton_opensSheaf U)).mono_terminal_from

/-- VIII.6.1: taking the sheaf of an open set is an isomorphism from the ordered set of open sets of
`X` to the ordered set of opens of the étale topos of `X`, that is, of subobjects of the final
sheaf. -/
noncomputable def opensOrderIso :
    X.Opens ≃o Subobject (⊤_ (Sheaf X.smallEtaleTopology (Type u))) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun U => Subobject.mk (terminal.from (opensSheaf U))) fun U V => by
      constructor
      · intro h
        exact (nonempty_opensSheaf_hom_iff U V).1 ⟨Subobject.ofMkLEMk _ _ h⟩
      · intro h
        obtain ⟨f⟩ := (nonempty_opensSheaf_hom_iff U V).2 h
        exact Subobject.mk_le_mk_of_comm f (terminal.hom_ext _ _))
    (fun S => by
      have hS : IsSubterminal (S : Sheaf X.smallEtaleTopology (Type u)) := by
        intro Z f g
        exact (cancel_mono S.arrow).1 (terminal.hom_ext _ _)
      obtain ⟨U, ⟨e⟩, -⟩ := existsUnique_opens_iso _ ((isSubterminal_iff _).1 hS)
      refine ⟨U, ?_⟩
      change Subobject.mk (terminal.from (opensSheaf U)) = S
      rw [← Subobject.mk_arrow S]
      exact Subobject.mk_eq_mk_of_comm _ _ e.symm (terminal.hom_ext _ _))

end SGA.SGA4.ExposeVIII
