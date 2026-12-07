/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.Factorial
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerShortExactIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerDegreeOne
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank
import StacksFrontier.AlgebraicGeometry.Perfect.GenericFreeCohomology

/-!
# SGA 2, XI.3.15: the determinant of a module with a finite free resolution

On a scheme, a locally free module `L` of finite rank `r` that has a finite resolution by free
modules of finite rank has a trivial determinant: `⋀ʳ L ≅ 𝒪_X`
(`nonempty_exteriorPower_iso_unit`). If `L` is invertible this says `L ≅ 𝒪_X`
(`determinantStatement`).

The proof is SGA's: for a short exact sequence `0 → K → F → M → 0` of locally free modules,
`det K ⊗ det M ≅ det F` ([Stacks, Tag 0B38]), and the kernels of the resolution are locally free.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ZeroObject

namespace SGA.SGA2.ExposeXI

variable {X : Scheme.{u}}

/-- `HasFreeResolution n M`: the module `M` has a resolution `0 → F_n → ⋯ → F_0 → M → 0` by free
modules of finite rank. -/
inductive HasFreeResolution : ℕ → X.Modules → Prop
  /-- A free module of finite rank is its own resolution. -/
  | free {M : X.Modules} (s : ℕ)
      (e : Nonempty (M ≅ SheafOfModules.free (ULift.{u} (Fin s)))) : HasFreeResolution 0 M
  /-- A resolution of the kernel of a surjection from a free module is continued by it. -/
  | step {n : ℕ} (S : ShortComplex X.Modules) (hS : S.ShortExact) (s : ℕ)
      (e : Nonempty (S.X₂ ≅ SheafOfModules.free (ULift.{u} (Fin s))))
      (h : HasFreeResolution n S.X₁) : HasFreeResolution (n + 1) S.X₃

/-- A resolution of a module is one of every isomorphic module. -/
theorem HasFreeResolution.of_iso {n : ℕ} {M N : X.Modules} (h : HasFreeResolution n M)
    (e : M ≅ N) : HasFreeResolution n N := by
  cases h with
  | free s h => exact .free s ⟨e.symm ≪≫ h.some⟩
  | step S hS s hF h =>
    refine .step (ShortComplex.mk S.f (S.g ≫ e.hom) (by rw [← Category.assoc, S.zero, zero_comp]))
      ?_ s hF h
    exact ShortComplex.shortExact_of_iso (S₁ := S)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)) hS

/-- The top exterior power in the notation used in this file. -/
abbrev wedge (M : X.Modules) (r : ℕ) : X.Modules :=
  (_root_.SheafOfModules.algebras _ M).exteriorPower r

/-- The free module of rank `s` has rank `s`. -/
theorem isFiniteLocallyFreeOfRank_of_iso_free {M : X.Modules} {s : ℕ}
    (e : M ≅ SheafOfModules.free (ULift.{u} (Fin s))) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M s :=
  have := AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_free
    (R := X.ringCatSheaf) s
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} e.symm this

/-- The top exterior power of a free module of rank `s` is `𝒪_X`. -/
theorem nonempty_wedge_iso_unit_of_iso_free {M : X.Modules} {s : ℕ}
    (e : M ≅ SheafOfModules.free (ULift.{u} (Fin s))) :
    Nonempty (wedge M s ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  classical
  let : LinearOrder (ULift.{u} (Fin s)) := LinearOrder.lift' Equiv.ulift Equiv.ulift.injective
  have e1 := Stacks.SheafOfModules.exteriorPowerFreeIsoOfIso (Opens.grothendieckTopology X) s
    (_root_.SheafOfModules.algebras _ M) e
  let : Unique (Set.powersetCard (ULift.{u} (Fin s)) s) :=
    { default := ⟨Finset.univ, by simp [Set.powersetCard]⟩
      uniq := fun t => Subtype.ext ((Finset.card_eq_iff_eq_univ t.1).mp (by
        have ht : t.1.card = s := t.2
        simp [ht])) }
  exact ⟨e1 ≪≫ Stacks.SheafOfModules.Invertible.freeUniqueIso _⟩

/-- If `K ⊗ M ≅ F`, `K ≅ 𝒪_X` and `F ≅ 𝒪_X`, then `M ≅ 𝒪_X`. -/
theorem nonempty_iso_unit_of_tensor {K M F : X.Modules}
    (e : ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj K).obj M ≅ F)
    (hK : Nonempty (K ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)))
    (hF : Nonempty (F ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules))) :
    Nonempty (M ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :=
  ⟨(Stacks.SheafOfModules.tensorSheafUnitLeftIso X.sheaf.obj X.ringCatSheaf.property M).symm ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).mapIso hK.some.symm).app M ≪≫ e ≪≫ hF.some⟩

/-- On a scheme with a point, isomorphic modules of constant rank have the same rank. -/
theorem rank_eq_of_iso {M N : X.Modules} (e : M ≅ N) (x : X) (r s : ℕ)
    (hr : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r)
    (hs : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} N s) : r = s := by
  let S : ShortComplex X.Modules := ShortComplex.mk (0 : (0 : X.Modules) ⟶ M) e.hom zero_comp
  have hS : S.ShortExact :=
    { exact := (ShortComplex.exact_iff_mono S rfl).2 (inferInstanceAs (Mono e.hom))
      mono_f := inferInstanceAs (Mono (0 : (0 : X.Modules) ⟶ M))
      epi_g := inferInstanceAs (Epi e.hom) }
  have h0 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ 0 := by
    have hz : IsZero (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin 0)) :
        X.Modules) := by
      refine (IsZero.iff_id_eq_zero _).mpr ?_
      refine Limits.Sigma.hom_ext _ _ fun i => i.down.elim0
    exact isFiniteLocallyFreeOfRank_of_iso_free ((isZero_zero _).iso hz)
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ 0 := h0
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₂ r := hr
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₃ s := hs
  have h := AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact S hS 0 r s x
  omega

/-- On a scheme with a point, the top exterior power of a module of constant rank with a free
resolution is `𝒪_X`. -/
theorem nonempty_wedge_iso_unit (x : X) {n : ℕ} {M : X.Modules} (h : HasFreeResolution n M) :
    ∀ r : ℕ, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r →
      Nonempty (wedge M r ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  induction h with
  | free s e =>
    intro r hr
    obtain rfl : r = s := rank_eq_of_iso e.some x r s hr
      (isFiniteLocallyFreeOfRank_of_iso_free (Iso.refl _))
    exact nonempty_wedge_iso_unit_of_iso_free e.some
  | step S hS s e hK ih =>
    intro r hr
    obtain ⟨e⟩ := e
    have h₂ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₂ s :=
      isFiniteLocallyFreeOfRank_of_iso_free e
    have hmono := hS.mono_f
    have hepi := hS.epi_g
    have hfl : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₁ := by
      have hk : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (kernel S.g) :=
        AlgebraicGeometry.isFiniteLocallyFree_kernel_of_epi_of_isFiniteLocallyFree S.g
          h₂.isFiniteLocallyFree hr.isFiniteLocallyFree
      exact @AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso _ _ _
        (show kernel S.g ≅ S.X₁ from
          IsLimit.conePointUniqueUpToIso (kernelIsKernel S.g) hS.fIsKernel) hk
    have h₁ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ (s - r) :=
      Stacks.Conormal.isFiniteLocallyFreeOfRank_X₁_of_shortExact S hS s r hfl h₂ hr
    have hadd : (s - r) + r = s :=
      (AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact S hS (s - r) s r x).symm
    obtain ⟨eK⟩ := ih (s - r) h₁
    cases r with
    | zero => exact ⟨(_root_.SheafOfModules.algebras _ S.X₃).exteriorPieceIso_zero⟩
    | succ k =>
      have e0 := @asIso _ _ _ _ _ (@Stacks.SheafOfModules.TopWedge.isIso_detComparison _ X.sheaf
        S.X₁ S.X₂ S.X₃ (_root_.SheafOfModules.algebras _ S.X₁)
        (_root_.SheafOfModules.algebras _ S.X₂) (_root_.SheafOfModules.algebras _ S.X₃)
        S.f S.g S.zero hS.exact hmono hepi (s - (k + 1)) k h₁ hr)
      have hw : Nonempty (wedge S.X₂ (s - (k + 1) + (k + 1)) ≅
          (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
        rw [hadd]
        exact nonempty_wedge_iso_unit_of_iso_free e
      exact nonempty_iso_unit_of_tensor e0 ⟨eK⟩ hw

/-- All modules on a scheme without points are isomorphic. -/
theorem nonempty_iso_of_isEmpty [IsEmpty X] (M N : X.Modules) : Nonempty (M ≅ N) := by
  have hz : ∀ P : X.Modules, IsZero P := fun P => by
    have hP : IsZero ((SheafOfModules.toSheaf X.ringCatSheaf).obj P) :=
      (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr fun x => isEmptyElim x
    refine (IsZero.iff_id_eq_zero P).mpr ?_
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    exact hP.eq_of_src _ _
  exact ⟨(hz M).iso (hz N)⟩

/-- **SGA 2 XI.3.15**: on a scheme, a locally free module `L` of rank `r` with a finite resolution
by free modules of finite rank has a trivial determinant, `⋀ʳ L ≅ 𝒪_X`.

Compared with SGA: `X` is a scheme (SGA: a ringed space) and the rank is constant. -/
theorem nonempty_exteriorPower_iso_unit {n : ℕ} {L : X.Modules} (h : HasFreeResolution n L) (r : ℕ)
    (hr : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L r) :
    Nonempty (wedge L r ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact nonempty_iso_of_isEmpty _ _
  · exact nonempty_wedge_iso_unit x h r hr

/-- XI.3.15 for invertible modules: an invertible module on a scheme with a finite resolution by
free modules of finite rank is isomorphic to `𝒪_X`. -/
theorem nonempty_iso_unit_of_hasFreeResolution {n : ℕ} {L : X.Modules}
    (h : HasFreeResolution n L) (hL : Stacks.Ample.IsInvertibleModule X L) :
    Nonempty (L ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  have hr : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
    (Stacks.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one L).1
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hL)
  obtain ⟨e⟩ := nonempty_exteriorPower_iso_unit h 1 hr
  exact ⟨(_root_.SheafOfModules.algebras _ L).exteriorPowerOneIso.symm ≪≫ e⟩

/-- In an exact sequence `0 → F_1 → F_2 → ⋯` whose terms `F_1, …, F_{k+1}` are free of finite rank,
the cokernel of `F_k → F_{k+1}` has a free resolution. -/
theorem hasFreeResolution_cokernel {n : ℕ} (F : ComposableArrows X.Modules (n + 2)) (hF : F.Exact)
    (h0 : IsZero (F.obj 0))
    (hfree : ∀ i : Fin (n + 3), 0 < i.val → i.val ≤ n →
      ∃ r : ℕ, Nonempty (F.obj i ≅ SheafOfModules.free (ULift.{u} (Fin r)))) :
    ∀ (k : ℕ) (hk : k + 1 ≤ n), HasFreeResolution k
      (cokernel (F.map' k (k + 1) (by omega) (by omega))) := by
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨r, ⟨e⟩⟩ := hfree ⟨1, by omega⟩ (by simp) (by simpa using hk)
    have hz : F.map' 0 (0 + 1) (by omega) (by omega) = 0 := h0.eq_of_src _ _
    exact .free r ⟨(cokernelIsoOfEq hz ≪≫ cokernelZeroIsoTarget) ≪≫ e⟩
  | succ k ih =>
    intro hk
    obtain ⟨r, ⟨e⟩⟩ := hfree ⟨k + 2, by omega⟩ (by simp) (by simpa using (by omega : k + 2 ≤ n))
    let f := F.map' k (k + 1) (by omega) (by omega)
    let g := F.map' (k + 1) (k + 1 + 1) (by omega) (by omega)
    have hw : f ≫ g = 0 := hF.toIsComplex.zero' k (k + 1) (k + 2) rfl rfl (by omega)
    have hex : (ShortComplex.mk f g hw).Exact := hF.exact' k (k + 1) (k + 2) rfl rfl (by omega)
    let d : cokernel f ⟶ F.obj' (k + 1 + 1) (by omega) := cokernel.desc f g hw
    have hd : Mono d := (ShortComplex.exact_iff_mono_cokernel_desc _).mp hex
    have hπ : cokernel.π f ≫ d = g := cokernel.π_desc _ _ _
    let S : ShortComplex X.Modules := ShortComplex.mk d (cokernel.π d) (cokernel.condition d)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel d
        mono_f := hd
        epi_g := inferInstanceAs (Epi (cokernel.π d)) }
    have hstep : HasFreeResolution (k + 1) (cokernel d) := .step S hS r ⟨e⟩ (ih (by omega))
    -- `coker g = coker d`, since `g` is `d` after an epimorphism
    exact hstep.of_iso ((cokernelEpiComp (cokernel.π f) d).symm ≪≫ cokernelIsoOfEq hπ)

/-- **SGA 2 XI.3.15** in the form recorded as `DeterminantStatement`: an invertible module `L` on a
scheme with an exact sequence `0 → F_n → ⋯ → F_1 → L → 0` of free modules of finite rank is
isomorphic to `𝒪_X`. -/
theorem determinantStatement : DeterminantStatement.{u} := by
  intro X L hL n F hF h0 hlast hfree ⟨eL⟩
  let g : F.obj ⟨n, by omega⟩ ⟶ F.obj ⟨n + 1, by omega⟩ := F.map' n (n + 1) (by omega) (by omega)
  -- the last map is onto `L`
  have hepi : Epi g := by
    have hw : g ≫ F.map' (n + 1) (n + 2) (by omega) (by omega) = 0 :=
      hF.toIsComplex.zero' n (n + 1) (n + 2) rfl rfl (by omega)
    have hex : (ShortComplex.mk g _ hw).Exact := hF.exact' n (n + 1) (n + 2) rfl rfl (by omega)
    exact (ShortComplex.exact_iff_epi _ (hlast.eq_of_tgt _ _)).mp hex
  suffices h : ∃ m, HasFreeResolution m L by
    obtain ⟨m, hm⟩ := h
    exact nonempty_iso_unit_of_hasFreeResolution hm hL
  cases n with
  | zero =>
    -- `L` is zero, so it is free of rank zero
    have hz : IsZero (F.obj ⟨0 + 1, by omega⟩) := by
      refine (IsZero.iff_id_eq_zero _).mpr ?_
      rw [← cancel_epi g]
      exact h0.eq_of_src _ _
    have hz' : IsZero (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin 0)) :
        X.Modules) := by
      refine (IsZero.iff_id_eq_zero _).mpr ?_
      refine Limits.Sigma.hom_ext _ _ fun i => i.down.elim0
    exact ⟨0, .free 0 ⟨eL.symm ≪≫ hz.iso hz'⟩⟩
  | succ k =>
    let f := F.map' k (k + 1) (by omega) (by omega)
    have hw : f ≫ g = 0 := hF.toIsComplex.zero' k (k + 1) (k + 2) rfl rfl (by omega)
    have hex : (ShortComplex.mk f g hw).Exact := hF.exact' k (k + 1) (k + 2) rfl rfl (by omega)
    have hcok : HasFreeResolution k (cokernel f) :=
      hasFreeResolution_cokernel F hF h0 hfree k (by omega)
    let d : cokernel f ⟶ F.obj ⟨k + 2, by omega⟩ := cokernel.desc f g hw
    have hd : Mono d := (ShortComplex.exact_iff_mono_cokernel_desc _).mp hex
    have hπ : cokernel.π f ≫ d = g := cokernel.π_desc _ _ _
    have hde : Epi d := by
      have : Epi (cokernel.π f ≫ d) := hπ ▸ hepi
      exact epi_of_epi (cokernel.π f) d
    have : IsIso d := isIso_of_mono_of_epi d
    exact ⟨k, hcok.of_iso (asIso d ≪≫ eL)⟩

end SGA.SGA2.ExposeXI
