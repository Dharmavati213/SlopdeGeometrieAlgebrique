/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.GroupSchemeSequence
import SGA.SGA1.ExposeXI.ZariskiComparison

/-!
# SGA 1, Exposé XI, 4.7: the exact sequence for locally trivial bundles

The classes of the locally trivial bundles under `G` form the set `H¹(S, 𝒪_S(G))`, where `𝒪_S(G)` is the ordinary
sheaf of sections of `G` over the open subsets of `S` (`ZariskiComparison`). XI.4.7 says that these sets have an
exact sequence as in XI.4.5, if the sequence `1 → G' → G → G'' → 1` is exact in this sense: `u : G' ⟶ G` is
a kernel of `v : G ⟶ G''`, and `G` locally has a section over `G''` (`IsLocallyTrivialSeq`).

We prove that the sequence of sheaves `𝒪_S(G')`, `𝒪_S(G)`, `𝒪_S(G'')` is then exact
(`IsLocallyTrivialSeq.isShortExact`), and the exact sequence of cohomology
(`IsLocallyTrivialSeq.cohomology_exact`). The groups need not be commutative, and they need not be affine.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry TopologicalSpace

namespace SGA.SGA1.ExposeXI

variable {S : Scheme.{u}} {G' G G'' : Over S} [GrpObj G'] [GrpObj G] [GrpObj G''] (u : G' ⟶ G)
  (v : G ⟶ G'') [IsMonHom u] [IsMonHom v]

/-- XI.4.7: the morphism of ordinary sheaves `𝒪_S(G) ⟶ 𝒪_S(H)` given by a homomorphism of group schemes. -/
noncomputable abbrev zariskiSheafMap {A B : Over S} [GrpObj A] [GrpObj B] (w : A ⟶ B) [IsMonHom w] :
    zariskiSheaf (yonedaGrpObj A) ⟶ zariskiSheaf (yonedaGrpObj B) :=
  Functor.whiskerLeft (opensToOver S).op (yonedaGrpObjMap w)

/-- XI.4.7: the sequence `1 → G' →u G →v G'' → 1` is exact in the sense of locally trivial bundles: `u` is a
kernel of `v`, and `G` locally has a section over `G''`. -/
structure IsLocallyTrivialSeq : Prop where
  injective (T : Over S) : Function.Injective fun x : T ⟶ G' ↦ x ≫ u
  exact (T : Over S) (g : T ⟶ G) : g ≫ v = 1 ↔ ∃ g' : T ⟶ G', g' ≫ u = g
  exists_section (y : G''.left) : ∃ (W : G''.left.Opens) (σ : W.toScheme ⟶ G.left),
    y ∈ W ∧ σ ≫ v.left = W.ι

variable {u v}

namespace IsLocallyTrivialSeq

variable (h : IsLocallyTrivialSeq u v)

include h

/-- XI.4.7: the sequence of ordinary sheaves `𝒪_S(G')`, `𝒪_S(G)`, `𝒪_S(G'')` is exact. -/
theorem isShortExact : PresheafOfGroups.IsShortExact (Opens.grothendieckTopology S)
    (zariskiSheafMap u) (zariskiSheafMap v) where
  injective U := h.injective _
  exact U g := h.exact _ g
  locallySurjective U₀ c := by
    let U : S.Opens := U₀
    let c' : (opensToOver S).obj U ⟶ G'' := c
    let R : Sieve U :=
      { arrows V f := ∃ g : (opensToOver S).obj V ⟶ G, g ≫ v = (opensToOver S).map f ≫ c'
        downward_closed := by
          rintro V W f ⟨g, hg⟩ a
          exact ⟨(opensToOver S).map a ≫ g, by
            rw [Category.assoc, hg, Functor.map_comp, Category.assoc]⟩ }
    refine ⟨R, ?_, fun V f hf ↦ hf⟩
    intro x hx
    obtain ⟨W, σ, hxW, hσ⟩ := h.exists_section (c'.left ⟨x, hx⟩)
    let W' : U.toScheme.Opens := c'.left ⁻¹ᵁ W
    let V : S.Opens := U.ι ''ᵁ W'
    have hVU : V ≤ U := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    refine ⟨V, homOfLE hVU, ?_, ⟨⟨x, hx⟩, hxW, rfl⟩⟩
    -- the composite `V → U → G''` lands in `W`
    let k : V.toScheme ⟶ G''.left := S.homOfLE hVU ≫ c'.left
    have hk : Set.range k ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      obtain ⟨z, hz, hzy⟩ := y.2
      have e : S.homOfLE hVU y = z := by
        apply Subtype.ext
        have : (S.homOfLE hVU ≫ U.ι) y = V.ι y := by rw [S.homOfLE_ι]
        exact this.trans hzy.symm
      change c'.left (S.homOfLE hVU y) ∈ W
      rw [e]
      exact hz
    let l : V.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι k hk
    have hl : l ≫ W.ι = k := IsOpenImmersion.lift_fac _ _ _
    have hgv : (l ≫ σ) ≫ v.left = k := by rw [Category.assoc, hσ, hl]
    refine ⟨Over.homMk (l ≫ σ) ?_, ?_⟩
    · change (l ≫ σ) ≫ G.hom = V.ι
      rw [← Over.w v, ← Category.assoc, hgv]
      have hc' : c'.left ≫ G''.hom = U.ι := Over.w c'
      exact (Category.assoc _ _ _).trans
        ((congrArg (S.homOfLE hVU ≫ ·) hc').trans (S.homOfLE_ι hVU))
    · ext
      exact hgv

/-- XI.4.7: the exact sequence of pointed sets
`1 → H⁰(S, G') → H⁰(S, G) → H⁰(S, G'') →∂ H¹(S, 𝒪_S(G')) → H¹(S, 𝒪_S(G)) → H¹(S, 𝒪_S(G''))`
for locally trivial bundles. Here `H⁰` is the group of sections over the open set `S`. -/
theorem cohomology_exact :
    Function.Injective ((zariskiSheafMap u).app (op ⊤)).hom ∧
    (∀ g, (zariskiSheafMap v).app (op ⊤) g = 1 ↔ ∃ g', (zariskiSheafMap u).app (op ⊤) g' = g) ∧
    (∀ c, h.isShortExact.connecting (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G))
          (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G'')) isTerminalTop c =
            H1.trivialClass _ _ (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G')) ↔
        ∃ g, (zariskiSheafMap v).app (op ⊤) g = c) ∧
    (∀ x, CategoryTheory.H1.map (zariskiSheafMap u)
          (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G)) x =
            H1.trivialClass _ _ (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G)) ↔
        ∃ c, h.isShortExact.connecting (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G))
          (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G'')) isTerminalTop c = x) ∧
    (∀ y, CategoryTheory.H1.map (zariskiSheafMap v)
          (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G'')) y =
            H1.trivialClass _ _ (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G'')) ↔
        ∃ x, CategoryTheory.H1.map (zariskiSheafMap u)
          (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G)) x = y) := by
  refine ⟨h.isShortExact.injective _, h.isShortExact.exact _, fun c ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact h.isShortExact.connecting_eq_trivialClass_iff _ _ _ isTerminalTop c
  · obtain ⟨P, rfl⟩ := H1.mk_surjective x
    exact h.isShortExact.map_eq_trivialClass_iff _ _ isTerminalTop P
  · obtain ⟨P, rfl⟩ := H1.mk_surjective y
    refine (h.isShortExact.map_p_eq_trivialClass_iff
      (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G))
      (isSheaf_zariskiSheaf (isSheaf_yonedaGrpObj G'')) P).trans
        ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q.class, hQ⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨Q, rfl⟩ := H1.mk_surjective x
    exact ⟨Q, hx⟩

end IsLocallyTrivialSeq

end SGA.SGA1.ExposeXI
