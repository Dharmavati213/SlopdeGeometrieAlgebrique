/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.InvertiblePushforwardPullback
import StacksFrontier.AlgebraicGeometry.PicardBaseChange.PuncturedSpectrumCompletion
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic
import StacksFrontier.AlgebraicGeometry.Meromorphic.RegularSectionExistence
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.ExtensionAcrossPoint

/-!
# SGA 2, Exposé XI, 3.1–3.7: parafactorial pairs and parafactorial local rings

Let `X` be a scheme, `Z ⊆ X` closed and `U = X ∖ Z`. SGA 2 XI.3.1 calls the pair `(X, Z)`
*parafactorial* if for every open `V` of `X` the restriction functor `𝐏(V) → 𝐏(V ∩ U)` between
the categories of invertible modules is an equivalence; XI.3.2 calls a noetherian local ring `A`
parafactorial if `(Spec A, {𝔪})` is. XI.3.4 (the analogue of X.3.5) characterizes full
faithfulness by `𝒪_X ≅ i_* 𝒪_U`, or by `depth 𝒪_{X,z} ≥ 2` on `Z`, and XI.3.5 says that `A` is
parafactorial iff `depth A ≥ 2` and `Pic(U) = 0`, `U` the punctured spectrum.

No library defines parafactoriality; this file does (`IsParafactorialPair`, `IsParafactorial`).
Invertible modules are `𝒪_X`-modules satisfying `Stacks.Ample.IsInvertibleModule` (locally free
of rank one, [Stacks, Tag 0B8M]); restriction to `V ∩ U` is the inverse image along the open
immersion `V ∩ U ⟶ V`; `Pic` is the Picard group of the Stacks Project in Lean
(`AlgebraicGeometry.Scheme.picardGroup`, [Stacks, Tag 01CX]), the group the Stacks results on
punctured spectra (Tags 0F2G–0F2I, 0FIX) are stated with.

## Main results

* `bijective_pullback_map_of_isIso_c`: if `𝒪_Y → b_* 𝒪_X` is an isomorphism, inverse image along
  `b` is fully faithful on invertible modules ([Stacks, Tag 0C5L]);
  `bijective_pullback_map_of_forall_isIso`: XI.3.4, (ii) ⇒ (i);
  `InvertibleHartogsStatement` is XI.3.4 itself.
* `isParafactorial_of_depth`: XI.3.5, "⇐"; `IsParafactorial.subsingleton_picardGroup`: XI.3.5,
  "⇒" for `Pic(U) = 0`; `isParafactorial_iff_of_depth`: XI.3.5 for rings of depth `≥ 2`.
  `ParafactorialLocalStatement` is XI.3.5 itself (the implication "parafactorial ⇒ depth ≥ 2" is
  not formalized).
* `isParafactorial_of_isParafactorial_adicCompletion`: XI.3.7, from [Stacks, Tag 0F2G], with
  `depth A ≥ 2` assumed.
* `ParafactorialPairStatement` (XI.3.3) and `ParafactorialDescentStatement` (XI.3.6) are
  statements.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

namespace SGA.SGA2.ExposeXI

/-! ### Invertible modules and inverse images -/

section Invertible

variable {X Y : Scheme.{u}}

/-- The inverse image of an invertible module is invertible ([Stacks, Tag 0B8L]). -/
instance isInvertibleModule_pullback (f : X ⟶ Y) (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] :
    Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback f).obj L) := by
  have : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 ‹_›
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 inferInstance

/-- On a scheme with trivial Picard group every invertible module is isomorphic to `𝒪_X`. -/
theorem nonempty_iso_unitModule_of_subsingleton [Subsingleton X.picardGroup] (N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X N] : Nonempty (N ≅ X.unitModule) := by
  have hN : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).2 ‹_›
  exact (X.picardClass_eq_zero_iff N hN).1 (Subsingleton.elim _ _)

/-- If `Pic(X) = 0`, every invertible module on `X` is the inverse image of an invertible module
along any `b : X ⟶ Y` (namely of `𝒪_Y`). -/
theorem exists_pullback_iso_of_subsingleton (b : X ⟶ Y) [Subsingleton X.picardGroup]
    (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N] :
    ∃ (L : Y.Modules) (_ : Stacks.Ample.IsInvertibleModule Y L),
      Nonempty ((Scheme.Modules.pullback b).obj L ≅ N) := by
  obtain ⟨e⟩ := nonempty_iso_unitModule_of_subsingleton N
  exact ⟨Y.unitModule, Stacks.Ample.isInvertibleModule_unit Y,
    ⟨Scheme.Modules.pullbackUnitIso b ≪≫ e.symm⟩⟩

/-- Every invertible module is the inverse image of an invertible module along an isomorphism. -/
theorem exists_pullback_iso_of_isIso (b : X ⟶ Y) [IsIso b] (N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X N] :
    ∃ (L : Y.Modules) (_ : Stacks.Ample.IsInvertibleModule Y L),
      Nonempty ((Scheme.Modules.pullback b).obj L ≅ N) :=
  ⟨(Scheme.Modules.pullback (inv b)).obj N, inferInstance,
    ⟨(Scheme.Modules.pullbackComp b (inv b)).app N ≪≫
      (Scheme.Modules.pullbackCongr (IsIso.hom_inv_id b)).app N ≪≫
      (Scheme.Modules.pullbackId X).app N⟩⟩

/-- Let `b : X ⟶ Y` be such that `𝒪_Y → b_* 𝒪_X` is an isomorphism. Then for every module `L` and
every invertible module `M` on `Y`, `Hom(L, M) → Hom(b^* L, b^* M)` is bijective: under
adjunction it is composition with the unit `M → b_* b^* M`, an isomorphism for `M` invertible
([Stacks, Tag 0C5L], `AlgebraicGeometry.Scheme.Modules.isIso_unit_app_of_isIso_c`). -/
theorem bijective_pullback_map_of_isIso_c (b : X ⟶ Y) [IsIso b.c] (L M : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y M] :
    Function.Bijective (fun φ : L ⟶ M ↦ (Scheme.Modules.pullback b).map φ) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction b
  have : IsIso (adj.unit.app M) := Scheme.Modules.isIso_unit_app_of_isIso_c b M
  have h : (adj.homEquiv L _) ∘ (fun φ : L ⟶ M ↦ (Scheme.Modules.pullback b).map φ) =
      fun φ ↦ φ ≫ adj.unit.app M := by
    funext φ
    simp only [Function.comp_apply, Adjunction.homEquiv_unit]
    exact (adj.unit.naturality φ).symm
  refine ((adj.homEquiv L _).bijective.of_comp_iff' _).1 ?_
  rw [h]
  exact ⟨fun φ ψ h ↦ (cancel_mono _).1 h, fun ψ ↦ ⟨ψ ≫ inv (adj.unit.app M), by simp⟩⟩

end Invertible

/-! ### XI.3.4: full faithfulness from `𝒪_X ≅ i_* 𝒪_U` -/

section Hartogs

variable {X : Scheme.{u}}

private lemma isIso_presheaf_map_of_eq_inf {U : X.Opens}
    (hU : ∀ S : X.Opens, IsIso (X.presheaf.map (homOfLE (inf_le_left : S ⊓ U ≤ S)).op))
    {S T : X.Opens} (h : T ≤ S) (e : T = S ⊓ U) : IsIso (X.presheaf.map (homOfLE h).op) := by
  subst e
  exact hU S

private lemma isIso_presheaf_map_congr {S T T' : X.Opens} (h : T ≤ S) (h' : T' ≤ S) (e : T = T')
    (hT : IsIso (X.presheaf.map (homOfLE h).op)) : IsIso (X.presheaf.map (homOfLE h').op) := by
  subst e
  exact hT

private lemma isIso_presheaf_map_of_eq {S T : X.Opens} (h : T ≤ S) (e : T = S) :
    IsIso (X.presheaf.map (homOfLE h).op) := by
  subst e
  have : homOfLE h = 𝟙 T := rfl
  rw [this, op_id, X.presheaf.map_id]
  infer_instance

/-- If `Γ(S, 𝒪_X) → Γ(S ∩ U, 𝒪_X)` is an isomorphism for every open `S` (that is,
`𝒪_X → i_* 𝒪_U` is an isomorphism), then so is `𝒪_V → j_* 𝒪_{V ∩ U}` for the open immersion
`j : V ∩ U ⟶ V`, for every open `V`. -/
theorem isIso_c_homOfLE {U : X.Opens}
    (hU : ∀ S : X.Opens, IsIso (X.presheaf.map (homOfLE (inf_le_left : S ⊓ U ≤ S)).op))
    (V : X.Opens) : IsIso (X.homOfLE (inf_le_left : V ⊓ U ≤ V)).c := by
  have happ : ∀ T : V.toScheme.Opens,
      IsIso ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).app T) := by
    intro T
    rw [Scheme.homOfLE_app]
    refine isIso_presheaf_map_of_eq_inf hU _ ?_
    rw [Scheme.ι_image_homOfLE_eq_ι_image_inf]
    have hT : V.ι ''ᵁ T ≤ V := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    rw [← inf_assoc, inf_eq_left.2 hT]
  have : ∀ T : V.toScheme.Opensᵒᵖ, IsIso ((X.homOfLE (inf_le_left : V ⊓ U ≤ V)).c.app T) :=
    fun T ↦ happ T.unop
  exact NatIso.isIso_of_isIso_app _

/-- XI.3.4, (ii) ⇒ (i): let `U` be open in `X` such that `𝒪_X → i_* 𝒪_U` is an isomorphism.
Then for every open `V` of `X` the restriction functor `𝐏(V) → 𝐏(V ∩ U)` is fully faithful.
(Only the target `M` needs to be invertible.) -/
theorem bijective_pullback_map_of_forall_isIso {U : X.Opens}
    (hU : ∀ S : X.Opens, IsIso (X.presheaf.map (homOfLE (inf_le_left : S ⊓ U ≤ S)).op))
    (V : X.Opens) (L M : V.toScheme.Modules) [Stacks.Ample.IsInvertibleModule V M] :
    Function.Bijective (fun φ : L ⟶ M ↦
      (Scheme.Modules.pullback (X.homOfLE (inf_le_left : V ⊓ U ≤ V))).map φ) :=
  have := isIso_c_homOfLE hU V
  bijective_pullback_map_of_isIso_c _ L M

/-- SGA 2 XI.3.4 (statement only; SGA proves it as X.3.5): for a locally noetherian scheme `X`
and an open `U` with complement `Z`, the following are equivalent:
(i) for every open `V` of `X`, the restriction functor `𝐏(V) → 𝐏(V ∩ U)` is fully faithful;
(ii) `𝒪_X → i_* 𝒪_U` is an isomorphism;
(iii) `depth 𝒪_{X,z} ≥ 2` for every `z ∈ Z`.
(ii) ⇒ (i) is `bijective_pullback_map_of_forall_isIso`. -/
def InvertibleHartogsStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (U : X.Opens), List.TFAE
    [∀ (V : X.Opens) (L M : V.toScheme.Modules), Stacks.Ample.IsInvertibleModule V L →
        Stacks.Ample.IsInvertibleModule V M →
        Function.Bijective (fun φ : L ⟶ M ↦
          (Scheme.Modules.pullback (X.homOfLE (inf_le_left : V ⊓ U ≤ V))).map φ),
      ∀ S : X.Opens, IsIso (X.presheaf.map (homOfLE (inf_le_left : S ⊓ U ≤ S)).op),
      ∀ x : X, x ∉ U →
        2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
          (X.presheaf.stalk x)]

end Hartogs

/-! ### XI.3.1–XI.3.3: the definitions -/

/-- SGA 2 XI.3.1: let `Z` be a closed subset of a scheme `X` and `U = X ∖ Z`. The pair `(X, Z)`
is *parafactorial* (`X` is parafactorial at the points of `Z`) if for every open `V` of `X` the
restriction functor `𝐏(V) → 𝐏(V ∩ U)` between the categories of invertible modules is an
equivalence of categories.

The equivalence is spelled out: restriction (the inverse image along the open immersion
`V ∩ U ⟶ V`) is bijective on morphisms between invertible modules (fully faithful) and every
invertible module on `V ∩ U` is isomorphic to the restriction of an invertible module on `V`
(essentially surjective). -/
def IsParafactorialPair (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) : Prop :=
  ∀ V : X.Opens,
    (∀ (L M : V.toScheme.Modules) [Stacks.Ample.IsInvertibleModule V L]
      [Stacks.Ample.IsInvertibleModule V M],
      Function.Bijective (fun φ : L ⟶ M ↦
        (Scheme.Modules.pullback (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V))).map φ)) ∧
    ∀ (N : (V ⊓ Z.compl).toScheme.Modules) [Stacks.Ample.IsInvertibleModule _ N],
      ∃ (L : V.toScheme.Modules) (_ : Stacks.Ample.IsInvertibleModule V L),
        Nonempty ((Scheme.Modules.pullback (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V))).obj L ≅ N)

/-- SGA 2 XI.3.2: a local ring `A` is *parafactorial* if the pair `(Spec A, {𝔪})` is
parafactorial (SGA asks `A` noetherian, which the definition does not need). -/
def IsParafactorial (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  IsParafactorialPair (Spec (.of A)) ⟨{closedPoint A}, isClosed_singleton_closedPoint A⟩

/-- SGA 2 XI.3.3 (statement only; SGA refers to EGA IV 21.13): for a locally noetherian scheme
`X` and a closed subset `Z`, the pair `(X, Z)` is parafactorial if and only if the local ring
`𝒪_{X,z}` is parafactorial for every `z ∈ Z`. -/
def ParafactorialPairStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X),
    IsParafactorialPair X Z ↔ ∀ z ∈ Z, IsParafactorial (X.presheaf.stalk z)

/-! ### XI.3.5: parafactorial local rings -/

section Local

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- The complement of the closed point of `Spec A` is the punctured spectrum. -/
lemma closedPoint_compl :
    (⟨{closedPoint A}, isClosed_singleton_closedPoint A⟩ :
      TopologicalSpace.Closeds (Spec (.of A))).compl = Stacks.puncturedSpectrum A :=
  rfl

private lemma isIso_homOfLE_of_eq {X : Scheme.{u}} {V W : X.Opens} (h : W ≤ V) (e : W = V) :
    IsIso (X.homOfLE h) := by
  subst e
  rw [show X.homOfLE h = 𝟙 _ from X.homOfLE_rfl W]
  infer_instance

/-- Equal opens have the same Picard group (a transport lemma). -/
lemma subsingleton_picardGroup_of_eq {X : Scheme.{u}} {W W' : X.Opens} (e : W = W')
    (h : Subsingleton W.toScheme.picardGroup) : Subsingleton W'.toScheme.picardGroup := by
  subst e
  exact h

/-- The Picard group of the spectrum of a local ring is trivial. -/
theorem subsingleton_picardGroup_spec : Subsingleton (Spec (.of A)).picardGroup := by
  refine Scheme.subsingleton_picardGroup _ fun L hL ↦ ?_
  have : AlgebraicGeometry.SheafOfModules.IsInvertible (Spec (CommRingCat.of A)).presheaf
      (Spec (CommRingCat.of A)).ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL
  exact nonempty_iso_unit_of_isInvertible_spec_isLocalRing A L

/-- For a local ring `A`, `Γ(S, 𝒪) → Γ(S ∩ U, 𝒪)` is an isomorphism for every open `S` of
`Spec A`, `U` the punctured spectrum, as soon as `depth A ≥ 2` (`Γ(U, 𝒪_U) = A`, SGA 2 III.3.4;
[Stacks, Tag 0BJY]): the only open containing the closed point is `Spec A`. -/
theorem isIso_presheaf_map_puncturedSpectrum [IsNoetherianRing A]
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A) (S : (Spec (.of A)).Opens) :
    IsIso ((Spec (.of A)).presheaf.map
      (homOfLE (inf_le_left : S ⊓ Stacks.puncturedSpectrum A ≤ S)).op) := by
  by_cases hS : closedPoint A ∈ S
  · obtain rfl : S = ⊤ := (closedPoint_mem_iff S).1 hS
    have h := Stacks.AlgebraicGeometry.PicardBaseChange.isIso_puncturedSpectrum_ι_appTop A hdepth
    rw [Scheme.Opens.ι_appTop] at h
    exact isIso_presheaf_map_congr _ _ (by rw [Scheme.Opens.ι_image_top, top_inf_eq]) h
  · refine isIso_presheaf_map_of_eq _ (inf_eq_left.2 fun x hx ↦ ?_)
    rintro rfl
    exact hS hx

/-- XI.3.5, "⇐": a noetherian local ring `A` of depth `≥ 2` whose punctured spectrum `U` has
trivial Picard group is parafactorial. -/
theorem isParafactorial_of_depth [IsNoetherianRing A]
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A)
    (hpic : Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup) :
    IsParafactorial A := by
  intro V
  refine ⟨fun L M _ _ ↦ ?_, fun N _ ↦ ?_⟩
  · exact bijective_pullback_map_of_forall_isIso
      (isIso_presheaf_map_puncturedSpectrum A hdepth) V L M
  · by_cases hV : closedPoint A ∈ V
    · obtain rfl : V = ⊤ := (closedPoint_mem_iff V).1 hV
      have : Subsingleton (Scheme.Opens.toScheme (X := Spec (.of A))
          (⊤ ⊓ (⟨{closedPoint A}, isClosed_singleton_closedPoint A⟩ :
            TopologicalSpace.Closeds (Spec (.of A))).compl)).picardGroup :=
        subsingleton_picardGroup_of_eq (top_inf_eq _).symm hpic
      exact exists_pullback_iso_of_subsingleton _ N
    · have : IsIso ((Spec (.of A)).homOfLE
          (inf_le_left : V ⊓ (⟨{closedPoint A}, isClosed_singleton_closedPoint A⟩ :
            TopologicalSpace.Closeds (Spec (.of A))).compl ≤ V)) := by
        refine isIso_homOfLE_of_eq _ (inf_eq_left.2 fun x hx ↦ ?_)
        rintro rfl
        exact hV hx
      exact exists_pullback_iso_of_isIso _ N

/-- XI.3.5, "⇒", for the Picard group: the punctured spectrum `U` of a parafactorial local ring
has trivial Picard group (every invertible module on `U` extends to `Spec A`, where it is
trivial). -/
theorem IsParafactorial.subsingleton_picardGroup {A : Type u} [CommRing A] [IsLocalRing A]
    (h : IsParafactorial A) : Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup := by
  obtain ⟨-, hess⟩ := h ⊤
  have := subsingleton_picardGroup_spec A
  have htop : Subsingleton (⊤ : (Spec (.of A)).Opens).toScheme.picardGroup :=
    Stacks.PuncturedSpectrumPicard.subsingleton_picard_of_schemeIso (Scheme.topIso _) this
  refine subsingleton_picardGroup_of_eq (top_inf_eq (⟨{closedPoint A},
    isClosed_singleton_closedPoint A⟩ : TopologicalSpace.Closeds (Spec (.of A))).compl) ?_
  refine Scheme.subsingleton_picardGroup _ fun N hN ↦ ?_
  have : Stacks.Ample.IsInvertibleModule _ N :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).1 hN
  obtain ⟨L, hL, ⟨e⟩⟩ := hess N
  obtain ⟨e'⟩ := nonempty_iso_unitModule_of_subsingleton L
  exact ⟨e.symm ≪≫ (Scheme.Modules.pullback _).mapIso e' ≪≫ Scheme.Modules.pullbackUnitIso _⟩

/-- XI.3.5 for rings of depth `≥ 2`: a noetherian local ring `A` with `depth A ≥ 2` is
parafactorial if and only if `Pic(U) = 0`, `U` its punctured spectrum. -/
theorem isParafactorial_iff_of_depth [IsNoetherianRing A]
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A) :
    IsParafactorial A ↔ Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup :=
  ⟨IsParafactorial.subsingleton_picardGroup, isParafactorial_of_depth A hdepth⟩

/-- SGA 2 XI.3.5 (statement): a noetherian local ring `A` is parafactorial if and only if
`depth A ≥ 2` and `Pic(U) = 0`, `U` the punctured spectrum of `A`. Proved: "⇐"
(`isParafactorial_of_depth`) and, in "⇒", `Pic(U) = 0`
(`IsParafactorial.subsingleton_picardGroup`); not proved: parafactorial ⇒ `depth A ≥ 2`, which
needs `Γ(U, 𝒪_U) = A ⇒ depth A ≥ 2` (SGA 2 III.3.4), not available in the Stacks vocabulary. -/
def ParafactorialLocalStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsParafactorial A ↔ 2 ≤ Module.depth A (maximalIdeal A) A ∧
      Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup

/-- `ParafactorialLocalStatement` reduces to its missing implication. -/
theorem parafactorialLocalStatement_of_depth
    (h : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      IsParafactorial A → 2 ≤ Module.depth A (maximalIdeal A) A) :
    ParafactorialLocalStatement.{u} := fun A _ _ _ ↦
  ⟨fun hA ↦ ⟨h A hA, hA.subsingleton_picardGroup⟩, fun ⟨hd, hp⟩ ↦ isParafactorial_of_depth A hd hp⟩

end Local

/-! ### XI.3.6–XI.3.7: descent -/

/-- SGA 2 XI.3.6 (statement only): let `X` be locally noetherian, `Z ⊆ X` closed and
`f : X₁ ⟶ X` faithfully flat and quasi-compact. If `(X₁, f⁻¹(Z))` is parafactorial, so is
`(X, Z)`. -/
def ParafactorialDescentStatement : Prop :=
  ∀ ⦃X X₁ : Scheme.{u}⦄ [IsLocallyNoetherian X] [IsLocallyNoetherian X₁] (f : X₁ ⟶ X) [Flat f]
    [Surjective f] [QuasiCompact f] (Z : TopologicalSpace.Closeds X),
    IsParafactorialPair X₁ ⟨f.base ⁻¹' Z, Z.isClosed.preimage f.base.hom.continuous⟩ →
      IsParafactorialPair X Z

open Stacks.AlgebraicGeometry.PicardBaseChange in
/-- XI.3.7: let `A` be a noetherian local ring. If its completion `Â` is parafactorial, so is
`A`: `Pic(U) → Pic(Û)` is injective ([Stacks, Tag 0F2G]) and `Pic(Û) = 0` by XI.3.5.

Compared with SGA: `depth A ≥ 2` is assumed. It follows from `depth Â ≥ 2`, depth being invariant
under completion ([Stacks, Tag 0337]), and `depth Â ≥ 2` from XI.3.5 for `Â`, whose implication
"parafactorial ⇒ depth `≥ 2`" is not formalized. -/
theorem isParafactorial_of_isParafactorial_adicCompletion (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A)
    (h : IsParafactorial (AdicCompletion (maximalIdeal A) A)) : IsParafactorial A := by
  have hc : Subsingleton
      (Stacks.puncturedSpectrum (AdicCompletion (maximalIdeal A) A)).toScheme.picardGroup :=
    h.subsingleton_picardGroup
  refine isParafactorial_of_depth A hdepth ?_
  exact (injective_schemePullbackClass_puncturedSpectrumCompletionMap A hdepth).subsingleton

end SGA.SGA2.ExposeXI
