/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ProperFiniteness
import SGA.SGA1.ExposeXII.HigherDirectImagesLocal
import SGA.SGA1.ExposeXII.RelativeComparisonLocal
import SGA.SGA1.ExposeXII.RelativeComparisonProjective

/-!
# SGA 1, XII.4.2

Let `f : X ⟶ Y` be a proper morphism of `ℂ`-schemes and `F` a coherent module on `X`. The maps
`θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` are isomorphisms (`relativeComparisonStatement`).

* The question is local on `Y`, so we may suppose that `Y` is affine (`isRelativelyComparable_of_affineOpens`).
* If `f` is projective, this is proved in `RelativeComparisonProjective`.
* In general we use induction on the support of `F`. So we may suppose that `X` is integral and that XII.4.2 holds for the
  modules supported on smaller closed sets. Chow's lemma gives a projective map `π : X' ⟶ X` that is an isomorphism over
  a nonempty open set, with `X'` projective over `Y`. For a high twist `F'` of `π^* F` we have `Rᵠ π_* F' = 0` for `q > 0`.
  So XII.4.2 for `X'` and `F'` gives XII.4.2 for `π_* F'`. There is a map `F ⟶ π_* F'` that is an isomorphism over a
  nonempty open set. So XII.4.2 holds for `F`.
-/

noncomputable section

open CategoryTheory Limits Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry TopCat.Presheaf

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open LocallyRingedSpace.Modules CohomologyAux

section Local

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.4.2 for `f` and `F`, if it holds for `f⁻¹(U) ⟶ U` and the restriction of `F`, for every affine open `U ⊆ Y`. -/
theorem isRelativelyComparable_of_affineOpens (F : X.Modules)
    (h : ∀ (U : Y.Opens), IsAffineOpen U →
      ∀ [(U : Scheme).Over (Spec (.of ℂ))] [((f ⁻¹ᵁ U : X.Opens) : Scheme).Over (Spec (.of ℂ))]
        [LocallyOfFiniteType ((U : Scheme) ↘ Spec (.of ℂ))] [IsSeparated ((U : Scheme) ↘ Spec (.of ℂ))]
        [LocallyOfFiniteType (((f ⁻¹ᵁ U : X.Opens) : Scheme) ↘ Spec (.of ℂ))]
        [IsSeparated (((f ⁻¹ᵁ U : X.Opens) : Scheme) ↘ Spec (.of ℂ))] [(f ∣_ U).IsOver (Spec (.of ℂ))],
        IsRelativelyComparable (f ∣_ U) ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F)) :
    IsRelativelyComparable f F := by
  refine isRelativelyComparable_of_openCover f F fun y ↦ ?_
  obtain ⟨U, hU, hyU⟩ : ∃ U : Y.Opens, IsAffineOpen U ∧ y ∈ U := by
    obtain ⟨U, hU, hyU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
      (show y ∈ (⊤ : Y.Opens) from trivial)
    exact ⟨U, hU, hyU⟩
  refine ⟨U, hyU, ?_⟩
  let oU : (U : Scheme).Over (Spec (.of ℂ)) := ⟨U.ι ≫ Y ↘ Spec (.of ℂ)⟩
  let oV : ((f ⁻¹ᵁ U : X.Opens) : Scheme).Over (Spec (.of ℂ)) := ⟨(f ⁻¹ᵁ U).ι ≫ X ↘ Spec (.of ℂ)⟩
  have a₁ : LocallyOfFiniteType ((U : Scheme) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Y ↘ Spec (.of ℂ)))
  have a₂ : IsSeparated ((U : Scheme) ↘ Spec (.of ℂ)) := inferInstanceAs (IsSeparated (U.ι ≫ Y ↘ Spec (.of ℂ)))
  have a₃ : LocallyOfFiniteType (((f ⁻¹ᵁ U : X.Opens) : Scheme) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType ((f ⁻¹ᵁ U).ι ≫ X ↘ Spec (.of ℂ)))
  have a₄ : IsSeparated (((f ⁻¹ᵁ U : X.Opens) : Scheme) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsSeparated ((f ⁻¹ᵁ U).ι ≫ X ↘ Spec (.of ℂ)))
  have a₅ : (f ∣_ U).IsOver (Spec (.of ℂ)) := by
    refine ⟨?_⟩
    change (f ∣_ U) ≫ U.ι ≫ Y ↘ Spec (.of ℂ) = (f ⁻¹ᵁ U).ι ≫ X ↘ Spec (.of ℂ)
    rw [morphismRestrict_ι_assoc]
    exact congrArg ((f ⁻¹ᵁ U).ι ≫ ·) (comp_over f (Spec (.of ℂ)))
  exact ⟨a₁, a₂, a₃, a₄, a₅, h U hU⟩

/-- XII.4.2 for a projective morphism. -/
theorem isRelativelyComparable_of_isHProjective' [IsHProjective f] (F : X.Modules) [F.IsCoherent] :
    IsRelativelyComparable f F := by
  refine isRelativelyComparable_of_affineOpens f F fun U hU ↦ ?_
  intro _ _ _ _ _ _ _
  have : IsAffine U := hU
  have hp : IsHProjective (f ∣_ U) := IsHProjective.of_isPullback (isPullback_morphismRestrict f U).flip
  have hq : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have ht : F.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  have hc : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsCoherent := ⟨inferInstance, inferInstance⟩
  exact isRelativelyComparable_of_isHProjective (f ∣_ U) _

end Local

section Integral

open IndexedProjectiveSpace

variable {Z Y : Scheme.{0}} [Z.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Z ↘ Spec (.of ℂ))]
  [IsSeparated (Z ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (g : Z ⟶ Y) [g.IsOver (Spec (.of ℂ))]

/-- The integral case, for `Y` affine: if XII.4.2 holds for `g` and all coherent modules supported on a closed set
different from `Z`, then it holds for `g` and all coherent modules. -/
theorem isRelativelyComparable_of_isIntegral [IsAffine Y] [IsIntegral Z] [IsProper g]
    (IH : ∀ N : Z.Modules, N.IsCoherent → ∀ T' : Set Z, IsClosed T' → T' ≠ Set.univ →
      VanishesOff N T' → IsRelativelyComparable g N)
    (G : Z.Modules) [G.IsCoherent] : IsRelativelyComparable g G := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of ℂ))
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have : IsAffineHom (pullback.diagonal (terminal.from Z)) := isAffineHom_diagonal_of_isSeparated g
  have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : G.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  obtain ⟨X', π, U, hπ, hsurj, hπg, hUne, hiso, hX'⟩ := exists_isHProjective_of_isProper g
  obtain ⟨σ, hσ, κ, hκ, hκπ⟩ := hπ.exists_isClosedImmersion
  subst hκπ
  obtain ⟨x₀⟩ : Nonempty X' := inferInstance
  obtain ⟨i₀, hi₀⟩ : ∃ i, κ x₀ ∈ basicOpen Z i := by
    have : κ x₀ ∈ (⨆ i, basicOpen Z i : ℙ(σ; Z).Opens) := by
      rw [iSup_basicOpen]; exact True.intro
    exact TopologicalSpace.Opens.mem_iSup.mp this
  have : Nonempty σ := ⟨i₀⟩
  have : IsAffineHom (pullback.diagonal (terminal.from ℙ(σ; Z))) :=
    isAffineHom_diagonal_of_isSeparated (ℙ(σ; Z) ↘ Z ≫ g)
  have : IsAffineHom (pullback.diagonal (terminal.from X')) :=
    isAffineHom_diagonal_of_isSeparated ((κ ≫ ℙ(σ; Z) ↘ Z) ≫ g)
  obtain ⟨N, V, hcov, hV⟩ := exists_cechCover Z
  let L := twistingSheaf σ Z
  let G' := (Scheme.Modules.pullback (κ ≫ ℙ(σ; Z) ↘ Z)).obj G
  have : G'.IsCoherent := ⟨inferInstance, inferInstance⟩
  obtain ⟨n₀, hn₀⟩ := exists_twist_acyclic κ G' V hV
  let n : ℕ := n₀.toNat
  have hn : (n : ℤ) ≥ n₀ := Int.self_le_toNat n₀
  let Fn := (L.pullback κ).twist G' (n : ℤ)
  have hFn : Fn.IsCoherent := inferInstance
  have hFnq : Fn.IsQuasicoherent := hFn.isQuasicoherent
  let Q := (Scheme.Modules.pushforward (κ ≫ ℙ(σ; Z) ↘ Z)).obj Fn
  have hQc : Q.IsCoherent := isCoherent_pushforward_of_isHProjective _ Fn
  have : Q.IsQuasicoherent := hQc.isQuasicoherent
  -- XII.4.2 for `π` and `F_n`, and for `g π` and `F_n`
  let oX' : X'.Over (Spec (.of ℂ)) := ⟨(κ ≫ ℙ(σ; Z) ↘ Z) ≫ Z ↘ Spec (.of ℂ)⟩
  have hπo : (κ ≫ ℙ(σ; Z) ↘ Z).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hπp : IsProper (κ ≫ ℙ(σ; Z) ↘ Z) := IsHProjective.isProper _
  have hl : LocallyOfFiniteType (X' ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType ((κ ≫ ℙ(σ; Z) ↘ Z) ≫ Z ↘ Spec (.of ℂ)))
  have hs : IsSeparated (X' ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsSeparated ((κ ≫ ℙ(σ; Z) ↘ Z) ≫ Z ↘ Spec (.of ℂ)))
  have hgo : ((κ ≫ ℙ(σ; Z) ↘ Z) ≫ g).IsOver (Spec (.of ℂ)) := inferInstance
  have hrel₁ : IsRelativelyComparable (κ ≫ ℙ(σ; Z) ↘ Z) Fn := isRelativelyComparable_of_isHProjective' _ Fn
  have hrel₂ : IsRelativelyComparable ((κ ≫ ℙ(σ; Z) ↘ Z) ≫ g) Fn := isRelativelyComparable_of_isHProjective _ Fn
  -- `Rᵠ π_* F_n = 0` for `q > 0`
  have hz₁ (q : ℕ) : IsZero (((LocallyRingedSpace.Modules.pushforward (κ ≫ ℙ(σ; Z) ↘ Z).toLRSHom).rightDerived
      (q + 1)).obj (show X'.toLocallyRingedSpace.Modules from Fn)) := by
    refine isZero_rightDerived_pushforward_of_affineCover (κ ≫ ℙ(σ; Z) ↘ Z) Fn V (fun i ↦ ?_) hcov q fun i ↦ ?_
    · have := hV (fun _ : Fin 1 ↦ i)
      rwa [cechOpen_const] at this
    · have := hn₀ n hn (fun _ : Fin 1 ↦ i) q
      rwa [cechOpen_const] at this
  have hz₂ (q : ℕ) : IsZero (((LocallyRingedSpace.Modules.pushforward
      (analyticMap (κ ≫ ℙ(σ; Z) ↘ Z))).rightDerived (q + 1)).obj ((modulesAn X').obj Fn)) := by
    have := hrel₁ (q + 1)
    exact ((modulesAn Z).map_isZero (hz₁ q)).of_iso
      (@asIso _ _ _ _ (relativeComparison (κ ≫ ℙ(σ; Z) ↘ Z) Fn (q + 1)) (hrel₁ (q + 1))).symm
  have hz₃ : IsIso ((relativeNatTrans (κ ≫ ℙ(σ; Z) ↘ Z)).app Fn) :=
    (isIso_derivedComparison_zero_iff (relativeNatTrans (κ ≫ ℙ(σ; Z) ↘ Z)) (injectiveResolution
      (show X'.toLocallyRingedSpace.Modules from Fn)) (InjectiveResolution.isExactUnder _ _)).mp
      ((isRelativelyComparable_iff (κ ≫ ℙ(σ; Z) ↘ Z) Fn).mp hrel₁ 0)
  have hQ : IsRelativelyComparable g Q :=
    (isRelativelyComparable_comp_iff (κ ≫ ℙ(σ; Z) ↘ Z) g ((κ ≫ ℙ(σ; Z) ↘ Z) ≫ g) rfl Fn hz₁ hz₂ hz₃).mp hrel₂
  -- multiplication by `xᵢⁿ`
  let s : L.sections n := homogeneousSection Z (MvPolynomial.isHomogeneous_X_pow i₀ n)
  let μ := (L.pullback κ).mulSection G' (s.pullback L κ)
  let φ : G ⟶ Q := unitPushPull (κ ≫ ℙ(σ; Z) ↘ Z) G ≫
    (Scheme.Modules.pushforward (κ ≫ ℙ(σ; Z) ↘ Z)).map μ
  obtain ⟨W, hWne, hWU, hWD⟩ := exists_open_preimage_le (κ ≫ ℙ(σ; Z) ↘ Z) U hUne
    (κ ⁻¹ᵁ basicOpen Z i₀) ⟨x₀, hi₀⟩
  have hφ : ∀ V' : Z.Opens, V' ≤ W → Function.Bijective (φ.app V') := by
    intro V' hV'
    have h1 := pullbackApp_bijective_of_isIso_morphismRestrict (κ ≫ ℙ(σ; Z) ↘ Z) U G
      (hV'.trans hWU)
    have hle : (κ ≫ ℙ(σ; Z) ↘ Z) ⁻¹ᵁ V' ≤ (L.pullback κ).U i₀ :=
      ((κ ≫ ℙ(σ; Z) ↘ Z).preimage_mono hV').trans hWD
    have hnv : (κ ≫ ℙ(σ; Z) ↘ Z) ⁻¹ᵁ V' ≤ (L.pullback κ).nonvanishingLocus (s.pullback L κ) := by
      rw [Scheme.LineBundle.nonvanishingLocus_pullback, nonvanishingLocus_homogeneousSection]
      refine hle.trans (κ.preimage_mono ?_)
      exact (toProj σ Z).preimage_mono (Proj.basicOpen_le_basicOpen_pow _ _ _)
    have h2 := (L.pullback κ).mulSection_app_bijective G' (s.pullback L κ) i₀ hle
      ((L.pullback κ).isUnit_of_le_nonvanishingLocus (s.pullback L κ) i₀ hle hnv)
    exact h2.comp h1
  -- a nonempty affine open set on which `φ` is bijective
  obtain ⟨z, hz⟩ := hWne
  obtain ⟨O, hO, hzO, hOW⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens) hz
  have hT : IsClosed ((O : Z.Opens) : Set Z)ᶜ := O.2.isClosed_compl
  have hTne : ((O : Z.Opens) : Set Z)ᶜ ≠ Set.univ := fun h ↦ (h ▸ Set.mem_univ z : z ∈ ((O : Z.Opens) : Set Z)ᶜ) hzO
  exact (isRelativelyComparable_iff_of_bijective g hO (fun N hN hN' ↦ IH N hN _ hT hTne hN') G Q φ (hφ O hOW)).mpr hQ

end Integral

section Proper

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.4.2 for `f` proper and `Y` affine. -/
theorem isRelativelyComparable_of_isProper_of_isAffine [IsAffine Y] [IsProper f] (F : X.Modules) [F.IsCoherent] :
    IsRelativelyComparable f F := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  refine prop_of_integral_step (X := X) (fun N ↦ IsRelativelyComparable f N)
    (fun N _ h ↦ IsRelativelyComparable.of_forall_eq_zero f N h)
    (fun S hS _ _ _ h₁ h₃ ↦ IsRelativelyComparable.of_shortExact_X₂ f (S := S) hS h₁ h₃) ?_ F
  intro Z ι _ _ hZ G hG
  let oZ : Z.Over (Spec (.of ℂ)) := ⟨ι ≫ X ↘ Spec (.of ℂ)⟩
  have hιo : ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hl : LocallyOfFiniteType (Z ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType (ι ≫ X ↘ Spec (.of ℂ)))
  have hs : IsSeparated (Z ↘ Spec (.of ℂ)) := inferInstanceAs (IsSeparated (ι ≫ X ↘ Spec (.of ℂ)))
  have hgo : (ι ≫ f).IsOver (Spec (.of ℂ)) := inferInstance
  have key (N : Z.Modules) (hN : N.IsCoherent) : IsRelativelyComparable (ι ≫ f) N ↔
      IsRelativelyComparable f ((Scheme.Modules.pushforward ι).obj N) :=
    have : N.IsQuasicoherent := hN.isQuasicoherent
    isRelativelyComparable_comp_iff_of_isFinite ι f (ι ≫ f) rfl N
  refine (key G hG).mp (isRelativelyComparable_of_isIntegral (ι ≫ f) (fun N hN T' hT' hT'ne hNT' ↦ ?_) G)
  exact (key N hN).mpr (hZ N hN T' hT' hT'ne hNT')

/-- XII.4.2: for `f : X ⟶ Y` proper and `F` coherent, the maps `θ_p : (Rᵖ f_* F)^an ⟶ Rᵖ f^an_* (F^an)` are
isomorphisms.

Difference from SGA: `X` and `Y` are separated over `ℂ`. -/
theorem isIso_relativeComparison_of_isProper [IsProper f] (F : X.Modules) [F.IsCoherent] (p : ℕ) :
    IsIso (relativeComparison f F p) := by
  refine isRelativelyComparable_of_affineOpens f F (fun U hU ↦ ?_) p
  intro _ _ _ _ _ _ _
  have : IsAffine U := hU
  have hp : IsProper (f ∣_ U) := inferInstance
  have hq : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have ht : F.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  have hc : ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj F).IsCoherent := ⟨inferInstance, inferInstance⟩
  exact isRelativelyComparable_of_isProper_of_isAffine (f ∣_ U) _

end Proper

/-- XII.4.2. -/
theorem relativeComparisonStatement : RelativeComparisonStatement := by
  intro X Y _ _ _ _ _ _ f _ _ F _ p
  exact isIso_relativeComparison_of_isProper f F p

end SGA.SGA1.ExposeXII.AnalyticGluing
