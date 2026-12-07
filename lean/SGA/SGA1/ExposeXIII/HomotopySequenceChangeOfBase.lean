/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FundamentalGroupNames
import SGA.SGA1.ExposeXIII.HomotopySequenceSemidirect

/-!
# SGA 1, Exposé XIII, 4.5.3: the group `π₁^L(X/S, g)` after a change of base

Let `o` be a section of `f : X ⟶ S`, and `X' ⟶ S'` the base change by `h : S' ⟶ S`, with the section `o'`. If the sequences of XIII 4.3 are exact, the group
`π₁(S)` acts on `π₁^L(X_s)`, and the group `π₁(S')` acts on `π₁^L(X'_{s'})`, which is the same group.

* `action_eq_of_square`: the group theory.
* `exists_actions_of_square`: XIII 4.5.3. The action of `π₁(S')` is the action of `π₁(S)`, by the map `π₁(S') → π₁(S)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Groups

variable {L : Set ℕ} {N G₁ Γ₁ G Γ : Type*} [Group N] [Group G₁] [Group Γ₁] [Group G] [Group Γ] [TopologicalSpace N] [TopologicalSpace G₁]
  [IsTopologicalGroup G₁] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Two short exact sequences with the same kernel `N`, a map between them, and compatible sections. The two actions on `N^L` are compatible. -/
theorem action_eq_of_square {j : N →* G₁} {p₁ : G₁ →* Γ₁} {j' : N →* G} {p : G →* Γ} (u : G₁ →* G) (v : Γ₁ →* Γ) (hu : Continuous u)
    (hj : Continuous j) (hj' : Continuous j') (huj : ∀ n, u (j n) = j' n) (hpv : ∀ g, p (u g) = v (p₁ g)) (hex₁ : p₁.comp j = 1)
    (hex : IsProLShortExact L j' p) {w₁ : Γ₁ →* G₁} {w : Γ →* G} (hw : ∀ c, u (w₁ c) = w (v c)) {φ₁ : Γ₁ →* MulAut (ProLQuotient L N)}
    {φ : Γ →* MulAut (ProLQuotient L N)} (e₁ : ProLQuotient L N ⋊[φ₁] Γ₁ ≃* PrimeQuotient L p₁) (e : ProLQuotient L N ⋊[φ] Γ ≃* PrimeQuotient L p)
    (he₁ : ∀ y, e₁ (SemidirectProduct.inl y) = proLToPrimeQuotient L j p₁ hj hex₁ y) (he₁' : ∀ c, e₁ (SemidirectProduct.inr c) = QuotientGroup.mk (w₁ c))
    (he : ∀ y, e (SemidirectProduct.inl y) = proLToPrimeQuotient L j' p hj' hex.1.1 y) (he' : ∀ c, e (SemidirectProduct.inr c) = QuotientGroup.mk (w c))
    (c : Γ₁) : φ₁ c = φ (v c) := by
  -- the map between the quotients
  have hker : primeKernel L p₁ ≤ (primeKernel L p).comap u := by
    rintro _ ⟨x, hx, rfl⟩
    let k : p₁.ker →* p.ker := (u.comp p₁.ker.subtype).codRestrict p.ker fun y ↦ by
      rw [MonoidHom.mem_ker]
      change p (u y.1) = 1
      rw [hpv, (MonoidHom.mem_ker).1 y.2, map_one]
    have hk : Continuous k := (hu.comp continuous_subtype_val).subtype_mk _
    exact ⟨k x, proLKernel_le_comap L k hk hx, rfl⟩
  let U : PrimeQuotient L p₁ →* PrimeQuotient L p := QuotientGroup.map _ _ u hker
  have hU (y : ProLQuotient L N) : U (proLToPrimeQuotient L j p₁ hj hex₁ y) = proLToPrimeQuotient L j' p hj' hex.1.1 y := by
    induction y using QuotientGroup.induction_on with
    | H n => exact congrArg (QuotientGroup.mk (s := primeKernel L p)) (huj n)
  refine MulEquiv.ext fun y ↦ SemidirectProduct.inl_injective (φ := φ) (e.injective ?_)
  have h₁ : e₁ (SemidirectProduct.inl (φ₁ c y)) = e₁ (SemidirectProduct.inr c) * e₁ (SemidirectProduct.inl y) * (e₁ (SemidirectProduct.inr c))⁻¹ := by
    simp only [SemidirectProduct.inl_aut, map_mul, map_inv]
  have h₂ : e (SemidirectProduct.inl (φ (v c) y)) =
      e (SemidirectProduct.inr (v c)) * e (SemidirectProduct.inl y) * (e (SemidirectProduct.inr (v c)))⁻¹ := by
    simp only [SemidirectProduct.inl_aut, map_mul, map_inv]
  have h₃ : U (e₁ (SemidirectProduct.inr c)) = e (SemidirectProduct.inr (v c)) := by
    rw [he₁', he', ← hw]
    rfl
  calc e (SemidirectProduct.inl (φ₁ c y)) = U (e₁ (SemidirectProduct.inl (φ₁ c y))) := by rw [he, he₁, hU]
    _ = e (SemidirectProduct.inr (v c)) * e (SemidirectProduct.inl y) * (e (SemidirectProduct.inr (v c)))⁻¹ := by
      rw [h₁, map_mul, map_mul, map_inv, h₃, he₁ y, hU y, ← he y]
    _ = e (SemidirectProduct.inl (φ (v c) y)) := h₂.symm

end Groups

section Scheme

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : X' ⟶ X} {h : S' ⟶ S} {o : S ⟶ X} {o' : S' ⟶ X'} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [ConnectedSpace X] [ConnectedSpace S] [ConnectedSpace X'] [ConnectedSpace S']

omit [IsSepClosed Ω] [ConnectedSpace X] [ConnectedSpace S] [ConnectedSpace X'] [ConnectedSpace S'] in
/-- The two names of the base point of `S`. -/
lemma basePoint_eq (hfg : g ≫ f = f' ≫ h) (x' : Spec (.of Ω) ⟶ X') : (x' ≫ f') ≫ h = (x' ≫ g) ≫ f := by
  rw [Category.assoc, Category.assoc, hfg]

omit [IsSepClosed Ω] [ConnectedSpace X] [ConnectedSpace S] [ConnectedSpace X'] [ConnectedSpace S'] in
/-- The base point of `X` lies on the section. -/
lemma basePoint_section (hfg : g ≫ f = f' ≫ h) (hoo : o' ≫ g = h ≫ o) {x' : Spec (.of Ω) ⟶ X'} (hx' : (x' ≫ f') ≫ o' = x') :
    ((x' ≫ g) ≫ f) ≫ o = x' ≫ g := by
  calc ((x' ≫ g) ≫ f) ≫ o = ((x' ≫ f') ≫ o') ≫ g := by simp only [Category.assoc, hoo, reassoc_of% hfg]
    _ = x' ≫ g := by rw [hx']

/-- The map `π₁(S') → π₁(S)`. -/
noncomputable def baseMap (hfg : g ≫ f = f' ≫ h) (x' : Spec (.of Ω) ⟶ X') : FundamentalGroup (x' ≫ f') →* FundamentalGroup ((x' ≫ g) ≫ f) :=
  (nameChange (basePoint_eq hfg x')).toMonoidHom.comp (FundamentalGroup.map h (x' ≫ f'))

omit [IsSepClosed Ω] in
/-- The sections `π₁(S') → π₁(X')` and `π₁(S) → π₁(X)` given by `o'` and `o` are compatible. -/
theorem exists_compatible_sections (hfg : g ≫ f = f' ≫ h) (ho : o ≫ f = 𝟙 S) (ho' : o' ≫ f' = 𝟙 S') (hoo : o' ≫ g = h ≫ o) (x' : Spec (.of Ω) ⟶ X')
    (hx' : (x' ≫ f') ≫ o' = x') : ∃ (w' : FundamentalGroup (x' ≫ f') →* FundamentalGroup x') (w : FundamentalGroup ((x' ≫ g) ≫ f) →* FundamentalGroup (x' ≫ g)),
      (FundamentalGroup.map f' x').comp w' = MonoidHom.id _ ∧ (FundamentalGroup.map f (x' ≫ g)).comp w = MonoidHom.id _ ∧
      w'.range = ((nameChange hx').toMonoidHom.comp (FundamentalGroup.map o' (x' ≫ f'))).range ∧
      w.range = ((nameChange (basePoint_section hfg hoo hx')).toMonoidHom.comp (FundamentalGroup.map o ((x' ≫ g) ≫ f))).range ∧
      ∀ c, FundamentalGroup.map g x' (w' c) = w (baseMap hfg x' c) := by
  obtain ⟨w', hw', hr'⟩ := exists_section_fundamentalGroup ho' x' hx'
  obtain ⟨w, hw, hr⟩ := exists_section_fundamentalGroup ho (x' ≫ g) (basePoint_section hfg hoo hx')
  refine ⟨w', w, hw', hw, hr', hr, fun c ↦ ?_⟩
  have h₁ : w' c ∈ w'.range := ⟨c, rfl⟩
  rw [hr'] at h₁
  obtain ⟨d, hd⟩ := h₁
  have hd' : nameChange hx' (FundamentalGroup.map o' (x' ≫ f') d) = w' c := hd
  have h₂ : FundamentalGroup.map g x' (w' c) ∈ w.range := by
    rw [hr]
    refine ⟨nameChange (basePoint_eq hfg x') (FundamentalGroup.map h (x' ≫ f') d), ?_⟩
    change nameChange (basePoint_section hfg hoo hx') (FundamentalGroup.map o ((x' ≫ g) ≫ f)
      (nameChange (basePoint_eq hfg x') (FundamentalGroup.map h (x' ≫ f') d))) = _
    rw [← hd', map_nameChange, map_nameChange, nameChange_trans, FundamentalGroup.map_comp_map_of_square hoo, nameChange_trans]
  obtain ⟨d', hd''⟩ := h₂
  have h₃ := congrArg (FundamentalGroup.map f (x' ≫ g)) hd''
  have h₄ : FundamentalGroup.map f (x' ≫ g) (w d') = d' := DFunLike.congr_fun hw d'
  have h₅ : FundamentalGroup.map f' x' (w' c) = c := DFunLike.congr_fun hw' c
  rw [h₄, FundamentalGroup.map_comp_map_of_square hfg x', h₅] at h₃
  rw [← hd'', h₃]
  rfl

omit [IsSepClosed Ω] in
/-- **XIII 4.5.3**: let `o` be a section of `f : X ⟶ S`, `h : S' ⟶ S`, and `f' : X' ⟶ S'` with a map `g : X' ⟶ X` over `h` and a section `o'` over `o` (for
instance the base change of `X`). Let `x'` be a geometric point of `X'` on the section, and `J : N → π₁(X', x')` a continuous map (for instance the map from the
fundamental group of a geometric fibre of `X'`, which is also a geometric fibre of `X`). Suppose that the sequences `1 → N^L → π'₁(X') → π₁(S') → 1` and
`1 → N^L → π'₁(X) → π₁(S) → 1` are exact (XIII 4.3). Then the action of `π₁(S')` on `N^L` given by `o'` (XIII 4.5) is the action of `π₁(S)` given by `o`, by the map
`π₁(S') → π₁(S)`. So `π₁^L(X'/S', o')` is the inverse image of `π₁^L(X/S, o)`.

(The finite étale group schemes over `S` are described here by groups with an action of `π₁(S)`.) -/
theorem exists_actions_of_square {L : Set ℕ} (hfg : g ≫ f = f' ≫ h) (ho : o ≫ f = 𝟙 S) (ho' : o' ≫ f' = 𝟙 S') (hoo : o' ≫ g = h ≫ o) (x' : Spec (.of Ω) ⟶ X')
    (hx' : (x' ≫ f') ≫ o' = x') {N : Type*} [Group N] [TopologicalSpace N] {J : N →* FundamentalGroup x'} (hJ : Continuous J)
    (hex' : IsProLShortExact L J (FundamentalGroup.map f' x'))
    (hex : IsProLShortExact L ((FundamentalGroup.map g x').comp J) (FundamentalGroup.map f (x' ≫ g))) :
    ∃ (φ' : FundamentalGroup (x' ≫ f') →* MulAut (ProLQuotient L N)) (φ : FundamentalGroup ((x' ≫ g) ≫ f) →* MulAut (ProLQuotient L N))
      (w' : FundamentalGroup (x' ≫ f') →* FundamentalGroup x') (w : FundamentalGroup ((x' ≫ g) ≫ f) →* FundamentalGroup (x' ≫ g))
      (e' : ProLQuotient L N ⋊[φ'] FundamentalGroup (x' ≫ f') ≃* PrimeQuotient L (FundamentalGroup.map f' x'))
      (e : ProLQuotient L N ⋊[φ] FundamentalGroup ((x' ≫ g) ≫ f) ≃* PrimeQuotient L (FundamentalGroup.map f (x' ≫ g))),
      w'.range = ((nameChange hx').toMonoidHom.comp (FundamentalGroup.map o' (x' ≫ f'))).range ∧
      w.range = ((nameChange (basePoint_section hfg hoo hx')).toMonoidHom.comp (FundamentalGroup.map o ((x' ≫ g) ≫ f))).range ∧
      (∀ n : N, e' (SemidirectProduct.inl (QuotientGroup.mk n)) = QuotientGroup.mk (J n)) ∧ (∀ c, e' (SemidirectProduct.inr c) = QuotientGroup.mk (w' c)) ∧
      (∀ n : N, e (SemidirectProduct.inl (QuotientGroup.mk n)) = QuotientGroup.mk (FundamentalGroup.map g x' (J n))) ∧
      (∀ c, e (SemidirectProduct.inr c) = QuotientGroup.mk (w c)) ∧ ∀ c, φ' c = φ (baseMap hfg x' c) := by
  obtain ⟨w', w, hw', hw, hr', hr, huw⟩ := exists_compatible_sections hfg ho ho' hoo x' hx'
  have hj : Continuous ((FundamentalGroup.map g x').comp J) := (FundamentalGroup.continuous_map _ _).comp hJ
  obtain ⟨φ', e', he'₁, he'₂⟩ := exists_semidirectProduct_of_isProLShortExact _ _ hJ hex' w' hw'
  obtain ⟨φ, e, he₁, he₂⟩ := exists_semidirectProduct_of_isProLShortExact _ _ hj hex w hw
  refine ⟨φ', φ, w', w, e', e, hr', hr, fun n ↦ he'₁ _, he'₂, fun n ↦ he₁ _, he₂, fun c ↦ ?_⟩
  exact action_eq_of_square (FundamentalGroup.map g x') (baseMap hfg x') (FundamentalGroup.continuous_map _ _) hJ hj (fun _ ↦ rfl)
    (fun σ ↦ FundamentalGroup.map_comp_map_of_square hfg x' σ) hex'.1.1 hex huw e' e he'₁ he'₂ he₁ he₂ c

end Scheme

end SGA.SGA1.ExposeXIII
