/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.ArrowSite

/-!
# SGA 4, Exposé XVIII, 3.1.15.4 and 3.1.20.2 for sheaves with coefficients

`ArrowSite` proves 3.1.15.1 and 3.1.15.4 for sheaves of sets. Here the same is done for sheaves with values in any
category `A` that has the needed limits and sheafification, such as abelian groups or modules over a fixed ring.

* `arrowSheafEquivAny` (3.1.15.1): the sheaves on `Γ(f)` with values in `A` are the sheaves on `C`.
* `nonempty_inverseImageArrowIso_any` (3.1.15.4): `f^* 𝓕` is the sheaf associated to `(U, V, φ) ↦ 𝓕(V)`.
* `nonempty_arrowUpperShriekIso` (3.1.20.2): for `K(U, V, φ) = 𝒜_V` in degree 0 (3.1.20.1), `K^! ≅ f^*`.

Differences from SGA. The ring is constant: the coefficients are a fixed category `A` (for instance `ModuleCat Λ`),
not modules over a sheaf of rings `𝒜`. In 3.1.20.2, `K^! 𝓕` is written as the sheaf associated to
`(U, V, φ) ↦ 𝓕(V)`; SGA writes `Hom_𝒜(𝒜_V, 𝓕)`, which is `𝓕(V)` (Yoneda). As in `ArrowSite`, the sites are small,
`D` has finite limits and `F` keeps them. Missing: 3.1.20.3 (`RK^! ≅ f^*`), and 3.1.16–3.1.19 in general.
-/

universe w w'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeXVIII

variable {C D : Type w} [SmallCategory C] [SmallCategory D] (F : D ⥤ C) [HasFiniteLimits D]
  [PreservesFiniteLimits F] (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  (A : Type*) [Category.{w'} A] [∀ X, HasLimitsOfShape (StructuredArrow X (Comma.fst (𝟭 C) F).op) A]

/-- XVIII.3.1.15.1, with values in `A`: the sheaves on `Γ(f)` are the same as the sheaves on `C`. A sheaf `G` on `C`
goes to the sheaf `(U, V, φ) ↦ G(U)`. -/
noncomputable def arrowSheafEquivAny : Sheaf J A ≌ Sheaf (arrowTopology F J) A :=
  (Functor.IsDenseSubsite.sheafEquiv (arrowTopology F J) J (Comma.fst (𝟭 C) F) A).symm

/-- The value of the equivalence 3.1.15.1 at an object `(U, V, φ)`. -/
theorem arrowSheafEquivAny_functor_obj (G : Sheaf J A) (X : (Comma (𝟭 C) F)ᵒᵖ) :
    ((arrowSheafEquivAny F J A).functor.obj G).obj.obj X = G.obj.obj (op X.unop.left) := rfl

variable {J} [HasWeakSheafify (arrowTopology F J) A]

/-- The functor that sends a sheaf `𝓕` on `D` to the sheaf associated to the presheaf `(U, V, φ) ↦ 𝓕(V)` on `Γ(f)`.
This is SGA's `K^!` for `K(U, V, φ) = 𝒜_V` (3.1.19, 3.1.20.1). -/
noncomputable def arrowInverseImageSheafAny : Sheaf K A ⥤ Sheaf (arrowTopology F J) A :=
  sheafToPresheaf K A ⋙ (Functor.whiskeringLeft _ _ A).obj (Comma.snd (𝟭 C) F).op ⋙
    presheafToSheaf (arrowTopology F J) A

/-- The functor `arrowInverseImageSheafAny` is left adjoint to the direct image along `V ↦ (F V, V, 𝟙)`. -/
noncomputable def arrowInverseImageSheafAnyAdj (hF : CoverPreserving K J F) :
    letI := isContinuous_arrowInverseImage F hF
    arrowInverseImageSheafAny F A (J := J) (K := K) ⊣
      (arrowInverseImage F).sheafPushforwardContinuous A K (arrowTopology F J) :=
  letI := isContinuous_arrowInverseImage F hF
  (((arrowAdjunction F).op.whiskerLeft A).comp
    (sheafificationAdjunction (arrowTopology F J) A)).restrictFullyFaithful
      (iC := sheafToPresheaf K A) (iD := 𝟭 (Sheaf (arrowTopology F J) A))
      (fullyFaithfulSheafToPresheaf K A) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- XVIII.3.1.15.4, with values in `A`: let `fL` be the inverse image `f^*`, that is, a left adjoint of the direct
image. For a sheaf `𝓕` on `D`, the sheaf `(U, V, φ) ↦ (f^* 𝓕)(U)` is the sheaf associated to the presheaf
`(U, V, φ) ↦ 𝓕(V)`, naturally in `𝓕`. -/
theorem nonempty_inverseImageArrowIso_any (hF : CoverPreserving K J F) [F.IsContinuous K J]
    {fL : Sheaf K A ⥤ Sheaf J A} (adj : fL ⊣ F.sheafPushforwardContinuous A K J) :
    Nonempty (fL ⋙ (arrowSheafEquivAny F J A).functor ≅ arrowInverseImageSheafAny F A (J := J) (K := K)) := by
  have := isContinuous_arrowInverseImage F hF
  let E := arrowSheafEquivAny F J A
  -- the direct image of `f` is the equivalence, followed by the direct image along `V ↦ (F V, V, 𝟙)`
  let i : F.sheafPushforwardContinuous A K J ≅
      E.functor ⋙ (arrowInverseImage F).sheafPushforwardContinuous A K (arrowTopology F J) :=
    Iso.refl _
  let a : arrowInverseImageSheafAny F A (J := J) (K := K) ⋙ E.inverse ⊣ F.sheafPushforwardContinuous A K J :=
    ((arrowInverseImageSheafAnyAdj F A hF).comp E.symm.toAdjunction).ofNatIsoRight i.symm
  exact ⟨Functor.isoWhiskerRight (adj.leftAdjointUniq a) E.functor ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ E.counitIso ≪≫ Functor.rightUnitor _⟩

/-- XVIII.3.1.20.2: take `K(U, V, φ) = 𝒜_V` in degree 0 (3.1.20.1), so that `K^! 𝓕` is the sheaf on `Γ(f)`
associated to `(U, V, φ) ↦ Hom(𝒜_V, 𝓕) = 𝓕(V)`. Then `K^! ≅ f^*`: read on `C` through the equivalence 3.1.15.1,
`K^! 𝓕` is `f^* 𝓕`, naturally in `𝓕`. Here the coefficients are a fixed category `A` (for instance modules over a
constant ring), and `f^*` is any left adjoint of the direct image. -/
theorem nonempty_arrowUpperShriekIso (hF : CoverPreserving K J F) [F.IsContinuous K J]
    {fL : Sheaf K A ⥤ Sheaf J A} (adj : fL ⊣ F.sheafPushforwardContinuous A K J) :
    Nonempty (arrowInverseImageSheafAny F A (J := J) (K := K) ⋙ (arrowSheafEquivAny F J A).inverse ≅ fL) := by
  obtain ⟨e⟩ := nonempty_inverseImageArrowIso_any F A hF adj
  exact ⟨Functor.isoWhiskerRight e.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (arrowSheafEquivAny F J A).unitIso.symm ≪≫ Functor.rightUnitor _⟩

end SGA.SGA4.ExposeXVIII
