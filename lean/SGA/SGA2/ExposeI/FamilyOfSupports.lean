/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.DerivedSupportedSections
import Mathlib.Topology.Sheaves.Stalks

/-!
# SGA 2, Exposé I, (1): sections with support in a family

Let `X` be a topological space. A family of supports on `X` (in the sense of Cartan) is a set `Φ` of closed subsets,
such that a closed subset of a member is a member, and a finite union of members is a member.

* `SupportFamily`: the families of supports;
* `gammaFamily Φ F`: (1), the group `Γ_Φ(F)` of the sections of `F` whose support belongs to `Φ`;
* `cohomologyWithSupports Φ n`: the derived functors `H^n_Φ(X, F)`;
* `SupportFamily.ofClosed Z`: the family of the closed subsets of `Z`;
* `gammaFamilyClosedIso`, `cohomologyWithSupportsClosedIso`: for this family, `Γ_Φ = Γ_Z`, as in (2), and
  `H^n_Φ(X, F) = H^n_Z(X, F)`, as stated after 2.1.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Topology

namespace SGA.SGA2.ExposeI

variable {X : TopCat.{u}}

/-- A family of supports on `X`: a set of closed subsets that contains the empty set, the closed subsets of
its members, and the unions of two members. -/
structure SupportFamily (X : TopCat.{u}) where
  /-- The members of the family. -/
  carrier : Set (Set X)
  isClosed : ∀ A ∈ carrier, IsClosed A
  empty_mem : ∅ ∈ carrier
  mem_of_subset : ∀ A ∈ carrier, ∀ B ⊆ A, IsClosed B → B ∈ carrier
  union_mem : ∀ A ∈ carrier, ∀ B ∈ carrier, A ∪ B ∈ carrier

/-- The support of a section over `X`. -/
def sectionSupport (F : Sheaf AddCommGrpCat.{u} X) (s : F.presheaf.obj (op ⊤)) : Set X :=
  {x | F.presheaf.germ ⊤ x (Opens.mem_top x) s ≠ 0}

/-- The support of a section is closed. -/
theorem isClosed_sectionSupport (F : Sheaf AddCommGrpCat.{u} X) (s : F.presheaf.obj (op ⊤)) :
    IsClosed (sectionSupport F s) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have h0 : F.presheaf.germ ⊤ x (Opens.mem_top x) s = F.presheaf.germ ⊤ x (Opens.mem_top x) 0 :=
    (not_not.mp hx).trans (map_zero _).symm
  obtain ⟨W, hxW, iU, iV, hW⟩ :=
    F.presheaf.germ_eq x (Opens.mem_top x) (Opens.mem_top x) s 0 h0
  refine ⟨W, fun w hw => not_not.mpr ?_, W.isOpen, hxW⟩
  rw [← F.presheaf.germ_res_apply iU w hw, hW, map_zero, map_zero]

/-- The support of a section is contained in the closed set `Z` exactly when the section is zero on the
complement of `Z`. -/
theorem sectionSupport_subset_iff (F : Sheaf AddCommGrpCat.{u} X) (s : F.presheaf.obj (op ⊤))
    (Z : Closeds X) : sectionSupport F s ⊆ Z ↔ s ∈ gammaZ F Z := by
  rw [mem_gammaZ_iff]
  constructor
  · intro h
    refine TopCat.Presheaf.section_ext F _ _ _ fun x hx => ?_
    rw [map_zero]
    refine (F.presheaf.germ_res_apply (homOfLE inf_le_left) x hx s).trans ?_
    by_contra hne
    exact hx.2 (h hne)
  · intro h x hx
    by_contra hxZ
    have hx' : x ∈ (⊤ ⊓ Z.compl : Opens X) := ⟨trivial, hxZ⟩
    refine hx ?_
    rw [← F.presheaf.germ_res_apply (homOfLE (inf_le_left : ⊤ ⊓ Z.compl ≤ ⊤)) x hx' s]
    exact (congrArg _ h).trans (map_zero _)

namespace SupportFamily

variable (Φ : SupportFamily X)

/-- The closed subsets of `Z`. -/
def ofClosed (Z : Closeds X) : SupportFamily X where
  carrier := {A | IsClosed A ∧ A ⊆ Z}
  isClosed _ hA := hA.1
  empty_mem := ⟨isClosed_empty, Set.empty_subset _⟩
  mem_of_subset _ hA _ hB hBc := ⟨hBc, hB.trans hA.2⟩
  union_mem _ hA _ hB := ⟨hA.1.union hB.1, Set.union_subset hA.2 hB.2⟩

end SupportFamily

/-- I, (1): `Γ_Φ(F)`, the group of the sections of `F` whose support belongs to `Φ`. -/
def gammaFamily (Φ : SupportFamily X) (F : Sheaf AddCommGrpCat.{u} X) :
    AddSubgroup (F.presheaf.obj (op ⊤)) where
  carrier := {s | sectionSupport F s ∈ Φ.carrier}
  zero_mem' := by
    have : sectionSupport F 0 = ∅ := by
      ext x
      simp [sectionSupport]
    rw [Set.mem_ofPred_eq, this]
    exact Φ.empty_mem
  neg_mem' {s} hs := by
    have : sectionSupport F (-s) = sectionSupport F s := by
      ext x
      simp [sectionSupport]
    rw [Set.mem_ofPred_eq, this]
    exact hs
  add_mem' {s t} hs ht := by
    refine Φ.mem_of_subset _ (Φ.union_mem _ hs _ ht) _ (fun x hx => ?_) (isClosed_sectionSupport F _)
    by_contra h
    rw [Set.mem_union, not_or] at h
    refine hx ?_
    rw [map_add, not_not.mp h.1, not_not.mp h.2, add_zero]

theorem mem_gammaFamily {Φ : SupportFamily X} {F : Sheaf AddCommGrpCat.{u} X}
    {s : F.presheaf.obj (op ⊤)} : s ∈ gammaFamily Φ F ↔ sectionSupport F s ∈ Φ.carrier :=
  Iff.rfl

/-- A map of sheaves makes the support of a section smaller. -/
theorem sectionSupport_map_subset {F G : Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    (s : F.presheaf.obj (op ⊤)) : sectionSupport G (f.hom.app (op ⊤) s) ⊆ sectionSupport F s := by
  intro x hx h
  refine hx ?_
  have hnat := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x trivial f.hom) s
  exact hnat.symm.trans ((congrArg ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) h).trans
    (map_zero _))

/-- The map `Γ_Φ(F) → Γ_Φ(G)` given by a map `F → G`. -/
def gammaFamilyMap (Φ : SupportFamily X) {F G : Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) :
    gammaFamily Φ F →+ gammaFamily Φ G where
  toFun s := ⟨f.hom.app (op ⊤) s.1, Φ.mem_of_subset _ s.2 _ (sectionSupport_map_subset f s.1)
    (isClosed_sectionSupport G _)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The functor `Γ_Φ`. -/
def gammaFamilyFunctor (Φ : SupportFamily X) : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} where
  obj F := AddCommGrpCat.of (gammaFamily Φ F)
  map f := AddCommGrpCat.ofHom (gammaFamilyMap Φ f)
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

instance (Φ : SupportFamily X) : (gammaFamilyFunctor Φ).Additive where
  map_add := by intros; ext s; rfl

/-- The derived functors `H^n_Φ(X, -)` of `Γ_Φ`. -/
def cohomologyWithSupports (Φ : SupportFamily X) (n : ℕ) :
    Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  (gammaFamilyFunctor Φ).rightDerived n

/-- I, (2): for the family of the closed subsets of `Z`, the functor `Γ_Φ` is `Γ_Z`. -/
def gammaFamilyClosedIso (Z : Closeds X) :
    gammaFamilyFunctor (SupportFamily.ofClosed Z) ≅ gammaZSectionsFunctor Z ⊤ :=
  NatIso.ofComponents
    (fun F => AddEquiv.toAddCommGrpIso (AddEquiv.addSubgroupCongr (by
      ext s
      rw [mem_gammaFamily, ← sectionSupport_subset_iff]
      exact ⟨fun h => h.2, fun h => ⟨isClosed_sectionSupport F s, h⟩⟩)))
    (fun f => by ext s; rfl)

/-- The remark after I.2.1: for the family `Φ` of the closed subsets of `Z`, `H^n_Φ(X, F) = H^n_Z(X, F)`. -/
def cohomologyWithSupportsClosedIso (Z : Closeds X) (n : ℕ) :
    cohomologyWithSupports (SupportFamily.ofClosed Z) n ≅ derivedGammaZSections Z ⊤ n :=
  rightDerivedFunctorIso (gammaFamilyClosedIso Z) n

end SGA.SGA2.ExposeI
