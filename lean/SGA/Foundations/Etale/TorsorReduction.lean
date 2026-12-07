/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageCompact
import SGA.Foundations.Etale.InverseImageTorsor
import SGA.Foundations.Etale.TorsorMulticocycle

/-!
# A torsor under an inverse image comes from finitely many sections

Let `m : T' ⟶ T` be a morphism, with `T'` quasi-compact and quasi-separated, `F` a sheaf of groups on `T` and `F'` its inverse
image on `T'`. Let `P'` be an `F'`-torsor.

* `exists_reduction`: there are affine étale schemes `U`, `N` over `T`, three maps `a, b, c : N ⟶ U` and a section `s` of `F`
  over `U` with `a^* s * b^* s = c^* s`, such that `P'` comes from a torsor under the inverse image of every sheaf of groups
  `E ⟶ F` to which `s` lifts together with this relation.

## References

* [J. Giraud, *Cohomologie non abélienne*, III 3.6 and VII 2.1][giraud1971]
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}}

/-- The fibre product of two étale schemes over an étale scheme. -/
def Etale.fibreOver {U V W : T.Etale} (a : U ⟶ W) (b : V ⟶ W) : T.Etale :=
  haveI := etale_etaleHom_left b
  haveI : Etale U.hom := U.prop
  Etale.mk (pullback.fst a.left b.left ≫ U.hom)

/-- The first projection. -/
def Etale.fibreOverFst {U V W : T.Etale} (a : U ⟶ W) (b : V ⟶ W) : Etale.fibreOver a b ⟶ U :=
  MorphismProperty.Over.homMk (pullback.fst a.left b.left) rfl

/-- The second projection. -/
def Etale.fibreOverSnd {U V W : T.Etale} (a : U ⟶ W) (b : V ⟶ W) : Etale.fibreOver a b ⟶ V :=
  MorphismProperty.Over.homMk (pullback.snd a.left b.left) (by
    have ha : a.left ≫ W.hom = U.hom := MorphismProperty.Over.w a
    have hb : b.left ≫ W.hom = V.hom := MorphismProperty.Over.w b
    change pullback.snd a.left b.left ≫ V.hom = pullback.fst a.left b.left ≫ U.hom
    rw [← ha, ← hb, pullback.condition_assoc])

lemma Etale.fibreOver_condition {U V W : T.Etale} (a : U ⟶ W) (b : V ⟶ W) :
    Etale.fibreOverFst a b ≫ a = Etale.fibreOverSnd a b ≫ b :=
  MorphismProperty.Over.Hom.ext pullback.condition

/-- A map to the fibre product. -/
def Etale.fibreOverLift {U V W Z : T.Etale} {a : U ⟶ W} {b : V ⟶ W} (p : Z ⟶ U) (q : Z ⟶ V) (h : p ≫ a = q ≫ b) :
    Z ⟶ Etale.fibreOver a b :=
  MorphismProperty.Over.homMk (pullback.lift p.left q.left (congrArg (fun r ↦ r.left) h)) (by
    change pullback.lift p.left q.left _ ≫ pullback.fst a.left b.left ≫ U.hom = Z.hom
    rw [pullback.lift_fst_assoc]
    exact MorphismProperty.Over.w p)

@[reassoc]
lemma Etale.fibreOverLift_fst {U V W Z : T.Etale} {a : U ⟶ W} {b : V ⟶ W} (p : Z ⟶ U) (q : Z ⟶ V)
    (h : p ≫ a = q ≫ b) : Etale.fibreOverLift p q h ≫ Etale.fibreOverFst a b = p :=
  MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)

@[reassoc]
lemma Etale.fibreOverLift_snd {U V W Z : T.Etale} {a : U ⟶ W} {b : V ⟶ W} (p : Z ⟶ U) (q : Z ⟶ V)
    (h : p ≫ a = q ≫ b) : Etale.fibreOverLift p q h ≫ Etale.fibreOverSnd a b = q :=
  MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)

lemma Etale.compactSpace_fibreOver {U V W : T.Etale} (a : U ⟶ W) (b : V ⟶ W) (hU : CompactSpace U.left)
    (hV : CompactSpace V.left) (hW : QuasiSeparatedSpace W.left) : CompactSpace (Etale.fibreOver a b).left :=
  inferInstanceAs (CompactSpace ↥(Limits.pullback a.left b.left))

/-- A map to the product of two étale schemes. -/
def Etale.prodLift {U V Z : T.Etale} (p : Z ⟶ U) (q : Z ⟶ V) : Z ⟶ Etale.fibreProd U V :=
  MorphismProperty.Over.homMk (pullback.lift p.left q.left
    ((MorphismProperty.Over.w p).trans (MorphismProperty.Over.w q).symm)) (by
    change pullback.lift p.left q.left _ ≫ pullback.fst U.hom V.hom ≫ U.hom = Z.hom
    rw [pullback.lift_fst_assoc]
    exact MorphismProperty.Over.w p)

@[reassoc]
lemma Etale.prodLift_fst {U V Z : T.Etale} (p : Z ⟶ U) (q : Z ⟶ V) :
    Etale.prodLift p q ≫ Etale.fibreFst U V = p :=
  MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)

@[reassoc]
lemma Etale.prodLift_snd {U V Z : T.Etale} (p : Z ⟶ U) (q : Z ⟶ V) :
    Etale.prodLift p q ≫ Etale.fibreSnd U V = q :=
  MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)

lemma Etale.prod_hom_ext {U V Z : T.Etale} {p q : Z ⟶ Etale.fibreProd U V}
    (h₁ : p ≫ Etale.fibreFst U V = q ≫ Etale.fibreFst U V) (h₂ : p ≫ Etale.fibreSnd U V = q ≫ Etale.fibreSnd U V) :
    p = q :=
  MorphismProperty.Over.Hom.ext (pullback.hom_ext (congrArg (fun r ↦ r.left) h₁) (congrArg (fun r ↦ r.left) h₂))

/-- A torsor over a quasi-compact scheme has a section over an affine étale cover. -/
lemma exists_affine_section [CompactSpace T] {F : T.Etaleᵒᵖ ⥤ GrpCat.{u}} (P : Torsor T.smallEtaleTopology F) :
    ∃ V : T.Etale, IsAffine V.left ∧ Surjective V.hom ∧ Nonempty (P.obj.obj (op V)) := by
  have key (x : T) : ∃ (V : T.Etale) (a : V ⟶ Etale.top T), IsAffine V.left ∧ x ∈ Set.range a.left ∧
      Nonempty (P.obj.obj (op V)) := by
    obtain ⟨V, a, v, ⟨p⟩, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Etale.top T)) x
    obtain ⟨V₁, b, hV₁, v₁, hv₁⟩ := Etale.exists_isAffine_nbhd V v
    exact ⟨V₁, b ≫ a, hV₁, ⟨v₁, (Scheme.Hom.comp_apply b.left a.left v₁).trans ((congrArg _ hv₁).trans hv)⟩,
      ⟨P.obj.map b.op p⟩⟩
  choose V a hV ha p using key
  obtain ⟨t, ht, hts⟩ := Etale.exists_finite_cover (K := Etale.top T) ‹_› V a fun x ↦ ⟨x, ha x⟩
  have : Finite t := ht.to_subtype
  obtain ⟨q, -⟩ := Etale.exists_section_coprod (fun x : t ↦ V x.1) P.toSheaf fun x ↦ (p x.1).some
  refine ⟨Etale.coprod fun x : t ↦ V x.1, Etale.isAffine_coprod _ fun x ↦ hV x.1, ?_, ⟨q⟩⟩
  have h₁ : (Etale.coprodDesc (fun x : t ↦ V x.1) fun x ↦ a x.1).left = (Etale.coprod fun x : t ↦ V x.1).hom :=
    (Category.comp_id _).symm.trans (MorphismProperty.Over.w (Etale.coprodDesc (fun x : t ↦ V x.1) fun x ↦ a x.1))
  rw [← h₁]
  exact hts

variable {m : T' ⟶ T} {F : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf T.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat)) {F' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf T'.smallEtaleTopology (F' ⋙ CategoryTheory.forget GrpCat))
  {α : ∀ W : T.Etale, F.obj (op W) →* F'.obj (op ((Etale.pullback m).obj W))}
  (H : IsInverseImageMap m (F ⋙ CategoryTheory.forget GrpCat) (F' ⋙ CategoryTheory.forget GrpCat) fun W g ↦ α W g)

include hF hF' H in
/-- A torsor under an inverse image comes from one section and one relation. -/
theorem exists_reduction [CompactSpace T'] [QuasiSeparatedSpace T'] (P' : Torsor T'.smallEtaleTopology F') :
    ∃ (U N : T.Etale) (_ : IsAffine U.left) (_ : IsAffine N.left) (a b c : N ⟶ U) (s : F.obj (op U)),
      F.map a.op s * F.map b.op s = F.map c.op s ∧
      ∀ (E : T.Etaleᵒᵖ ⥤ GrpCat.{u}) (φ : E ⟶ F) (t : E.obj (op U)), φ.app (op U) t = s →
        E.map a.op t * E.map b.op t = E.map c.op t →
        ∀ (E' : T'.Etaleᵒᵖ ⥤ GrpCat.{u})
          (_ : Presieve.IsSheaf T'.smallEtaleTopology (E' ⋙ CategoryTheory.forget GrpCat))
          (β : ∀ W : T.Etale, E.obj (op W) →* E'.obj (op ((Etale.pullback m).obj W)))
          (_ : ∀ ⦃W W' : T.Etale⦄ (q : W' ⟶ W) (x : E.obj (op W)),
            E'.map ((Etale.pullback m).map q).op (β W x) = β W' (E.map q.op x))
          (φ' : E' ⟶ F') (_ : ∀ (W : T.Etale) (x : E.obj (op W)), φ'.app _ (β W x) = α W (φ.app (op W) x)),
          ∃ P₀ : Torsor T'.smallEtaleTopology E', Nonempty (Torsor.HomOver φ' P₀ P') := by
  -- a section over a cover
  obtain ⟨V, hV, hVs, ⟨p⟩⟩ := exists_affine_section P'
  let R₀ := Etale.fibreProd V V
  let v : V.left ⟶ T' := V.hom
  have hR₀ : CompactSpace R₀.left := inferInstanceAs (CompactSpace ↥(Limits.pullback v v))
  have hR₀s : QuasiSeparatedSpace R₀.left := by
    have : QuasiSeparated (pullback.fst v v) := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst v v)
  let g₀ : F'.obj (op R₀) := P'.diff (P'.obj.map (Etale.fibreSnd V V).op p) (P'.obj.map (Etale.fibreFst V V).op p)
  -- the cocycle comes from a section of `F` over `U`
  let A := PresheafOfGroups.toSheaf F hF
  have HA : IsInverseImageMap m A.obj (F' ⋙ CategoryTheory.forget GrpCat) fun W g ↦ α W g := H
  obtain ⟨R, r, U, k, s, hR, hU, hrs, hg⟩ := HA.exists_cover hF' hR₀ g₀
  let d₀ : R ⟶ V := r ≫ Etale.fibreFst V V
  let d₁ : R ⟶ V := r ≫ Etale.fibreSnd V V
  have hVs' : QuasiSeparatedSpace V.left := inferInstance
  have hRc : CompactSpace R.left := inferInstance
  -- the composable triples
  let T₂ := Etale.fibreOver d₁ d₀
  have hT₂ : CompactSpace T₂.left := Etale.compactSpace_fibreOver d₁ d₀ hRc hRc hVs'
  let q₁ : T₂ ⟶ R := Etale.fibreOverFst d₁ d₀
  let q₂ : T₂ ⟶ R := Etale.fibreOverSnd d₁ d₀
  let e : T₂ ⟶ R₀ := Etale.prodLift (q₁ ≫ d₀) (q₂ ≫ d₁)
  let T₃ := Etale.fibreOver e r
  have hT₃ : CompactSpace T₃.left := Etale.compactSpace_fibreOver e r hT₂ hRc hR₀s
  let r₁ : T₃ ⟶ R := Etale.fibreOverFst e r ≫ q₁
  let r₂ : T₃ ⟶ R := Etale.fibreOverFst e r ≫ q₂
  let r₃ : T₃ ⟶ R := Etale.fibreOverSnd e r
  -- the cocycle of `P'` on `R`
  have hgR {W : T'.Etale} (z : W ⟶ R) : F'.map (z ≫ k).op (α U s) =
      P'.diff (P'.obj.map (z ≫ d₁).op p) (P'.obj.map (z ≫ d₀).op p) := by
    have hg' : F'.map r.op g₀ = F'.map k.op (α U s) := hg
    rw [op_comp, Functor.map_comp_apply, ← hg', P'.map_diff, P'.map_diff]
    have e₁ : z ≫ d₁ = (z ≫ r) ≫ Etale.fibreSnd V V := (Category.assoc _ _ _).symm
    have e₀ : z ≫ d₀ = (z ≫ r) ≫ Etale.fibreFst V V := (Category.assoc _ _ _).symm
    rw [e₁, e₀, op_comp (f := z ≫ r), op_comp (f := z ≫ r), Functor.map_comp_apply, Functor.map_comp_apply, op_comp,
      Functor.map_comp_apply, Functor.map_comp_apply]
  -- the relation
  let U₂ := Etale.fibreProd U U
  let U₃ := Etale.fibreProd U₂ U
  let u₁ : U₃ ⟶ U := Etale.fibreFst U₂ U ≫ Etale.fibreFst U U
  let u₂ : U₃ ⟶ U := Etale.fibreFst U₂ U ≫ Etale.fibreSnd U U
  let u₃ : U₃ ⟶ U := Etale.fibreSnd U₂ U
  let k₃ : T₃ ⟶ (Etale.pullback m).obj U₃ :=
    Etale.liftFibreProd (Etale.liftFibreProd (r₁ ≫ k) (r₂ ≫ k)) (r₃ ≫ k)
  have hk₁ : k₃ ≫ (Etale.pullback m).map u₁ = r₁ ≫ k := by
    rw [Functor.map_comp, Etale.liftFibreProd_fst_assoc, Etale.liftFibreProd_fst]
  have hk₂ : k₃ ≫ (Etale.pullback m).map u₂ = r₂ ≫ k := by
    rw [Functor.map_comp, Etale.liftFibreProd_fst_assoc, Etale.liftFibreProd_snd]
  have hk₃ : k₃ ≫ (Etale.pullback m).map u₃ = r₃ ≫ k := Etale.liftFibreProd_snd _ _
  have hmap {W : T.Etale} {Z : T'.Etale} (z : Z ⟶ (Etale.pullback m).obj W) (u : W ⟶ U) :
      F'.map z.op (α W (F.map u.op s)) = F'.map (z ≫ (Etale.pullback m).map u).op (α U s) := by
    have h₁ : F'.map ((Etale.pullback m).map u).op (α U s) = α W (F.map u.op s) := H.naturality u s
    rw [← h₁, ← Functor.map_comp_apply, ← op_comp]
  have hrel : F'.map k₃.op (α U₃ (F.map u₁.op s * F.map u₂.op s)) = F'.map k₃.op (α U₃ (F.map u₃.op s)) := by
    rw [map_mul, map_mul, hmap, hmap, hmap, hk₁, hk₂, hk₃, hgR, hgR, hgR]
    have e₁ : r₁ ≫ d₁ = r₂ ≫ d₀ := by
      rw [Category.assoc, Category.assoc, Etale.fibreOver_condition]
    have e₂ : r₁ ≫ d₀ = r₃ ≫ d₀ := by
      have h₁ := congrArg (· ≫ Etale.fibreFst V V) (Etale.fibreOver_condition e r)
      simp only [Category.assoc] at h₁
      rw [Etale.prodLift_fst] at h₁
      rw [Category.assoc, h₁]
    have e₃ : r₂ ≫ d₁ = r₃ ≫ d₁ := by
      have h₁ := congrArg (· ≫ Etale.fibreSnd V V) (Etale.fibreOver_condition e r)
      simp only [Category.assoc] at h₁
      rw [Etale.prodLift_snd] at h₁
      rw [Category.assoc, h₁]
    rw [← e₁, ← e₂, ← e₃, e₁, P'.diff_mul_diff]
  obtain ⟨V₃, a₃, N, n, l, hN, ha₃, hl, hNrel⟩ := HA.exists_cover_map_eq hT₃ k₃ hrel
  refine ⟨U, N, hU, hN, n ≫ u₁, n ≫ u₂, n ≫ u₃, s, ?_, fun E φ t ht htr E' hE' β hβ φ' hφ' ↦ ?_⟩
  · have h₁ : F.map n.op (F.map u₁.op s * F.map u₂.op s) = F.map n.op (F.map u₃.op s) := hNrel
    rw [map_mul] at h₁
    simpa only [op_comp, Functor.map_comp_apply] using h₁
  -- the cocycle of `E'`
  have hcov : ∀ x : T', ∃ y, V.hom y = x := fun x ↦ hVs.surj x
  let M : Torsor.Multicocycle T'.smallEtaleTopology E' V :=
    { R := R
      d₀ := d₀
      d₁ := d₁
      covers := fun {W} a b ↦ by
        refine ⟨Sieve.generate (Presieve.singleton (Etale.fibreOverFst (Etale.prodLift a b) r)), ?_, ?_⟩
        · refine (mem_smallEtaleTopology_iff _ _).2 fun w ↦ ?_
          obtain ⟨y, hy⟩ := hrs.surj ((Etale.prodLift a b).left w)
          obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback (f := (Etale.prodLift a b).left) (g := r.left) w y hy.symm
          exact ⟨_, _, z, Sieve.le_generate _ _ _ (Presieve.singleton_self _), hz⟩
        · rintro Z z ⟨Z', z', _, ⟨⟩, rfl⟩
          have h₁ := Etale.fibreOver_condition (Etale.prodLift a b) r
          refine ⟨z' ≫ Etale.fibreOverSnd _ r, ?_, ?_⟩
          · rw [Category.assoc, Category.assoc, ← reassoc_of% h₁, Etale.prodLift_fst]
          · rw [Category.assoc, Category.assoc, ← reassoc_of% h₁, Etale.prodLift_snd]
      g := E'.map k.op (β U t)
      mul_eq := fun {W} x₁ x₂ x₃ h₁ h₂ h₃ ↦ by
        -- the map to the composable triples
        let y₂ : W ⟶ T₂ := Etale.fibreOverLift x₁ x₂ h₁
        have hy₁ : y₂ ≫ q₁ = x₁ := Etale.fibreOverLift_fst _ _ _
        have hy₂ : y₂ ≫ q₂ = x₂ := Etale.fibreOverLift_snd _ _ _
        have hye : y₂ ≫ e = x₃ ≫ r := by
          refine Etale.prod_hom_ext ?_ ?_
          · rw [Category.assoc, Category.assoc, Etale.prodLift_fst, reassoc_of% hy₁, h₂]
          · rw [Category.assoc, Category.assoc, Etale.prodLift_snd, reassoc_of% hy₂, h₃]
        let y : W ⟶ T₃ := Etale.fibreOverLift y₂ x₃ hye
        have hyf : y ≫ Etale.fibreOverFst e r = y₂ := Etale.fibreOverLift_fst _ _ _
        have hyr₁ : y ≫ r₁ = x₁ := by rw [reassoc_of% hyf, hy₁]
        have hyr₂ : y ≫ r₂ = x₂ := by rw [reassoc_of% hyf, hy₂]
        have hyr₃ : y ≫ r₃ = x₃ := Etale.fibreOverLift_snd _ _ _
        -- it is enough to look at a cover
        have hcov : Sieve.generate (Presieve.singleton (Etale.fibreOverFst y a₃)) ∈ T'.smallEtaleTopology W := by
          refine (mem_smallEtaleTopology_iff _ _).2 fun w ↦ ?_
          obtain ⟨v₃, hv₃⟩ := ha₃.surj (y.left w)
          obtain ⟨z, hz, -⟩ := Pullback.exists_preimage_pullback (f := y.left) (g := a₃.left) w v₃ hv₃.symm
          exact ⟨_, _, z, Sieve.le_generate _ _ _ (Presieve.singleton_self _), hz⟩
        refine (hE' _ hcov).isSeparatedFor.ext ?_
        rintro Z z ⟨Z', z', _, ⟨⟩, rfl⟩
        let ζ := z' ≫ Etale.fibreOverFst y a₃
        let ξ := z' ≫ Etale.fibreOverSnd y a₃
        have hζ : ζ ≫ y = ξ ≫ a₃ := by
          rw [Category.assoc, Category.assoc, Etale.fibreOver_condition]
        have key {x : W ⟶ R} {ρ : T₃ ⟶ R} {u : U₃ ⟶ U} (hx : y ≫ ρ = x) (hu : k₃ ≫ (Etale.pullback m).map u = ρ ≫ k) :
            E'.map ζ.op (E'.map x.op (E'.map k.op (β U t))) = E'.map (ξ ≫ l).op (β N (E.map (n ≫ u).op t)) := by
          have h₁ : E'.map ((Etale.pullback m).map (n ≫ u)).op (β U t) = β N (E.map (n ≫ u).op t) := hβ _ _
          rw [← h₁]
          simp only [← Functor.map_comp_apply, ← op_comp]
          have h₃ : l ≫ (Etale.pullback m).map (n ≫ u) = a₃ ≫ ρ ≫ k := by
            rw [Functor.map_comp, ← Category.assoc, hl, Category.assoc, hu]
          have h₄ : ζ ≫ x = ξ ≫ a₃ ≫ ρ :=
            ((congrArg (ζ ≫ ·) hx.symm).trans (Category.assoc ζ y ρ).symm).trans
              ((congrArg (· ≫ ρ) hζ).trans (Category.assoc ξ a₃ ρ))
          have h₂ : ζ ≫ x ≫ k = (ξ ≫ l) ≫ (Etale.pullback m).map (n ≫ u) :=
            ((Category.assoc ζ x k).symm.trans (congrArg (· ≫ k) h₄)).trans
              (((Category.assoc ξ (a₃ ≫ ρ) k).trans (congrArg (ξ ≫ ·) ((Category.assoc a₃ ρ k).trans h₃.symm))).trans
                (Category.assoc ξ l _).symm)
          rw [h₂]
        change E'.map ζ.op (E'.map x₁.op (E'.map k.op (β U t)) * E'.map x₂.op (E'.map k.op (β U t))) =
          E'.map ζ.op (E'.map x₃.op (E'.map k.op (β U t)))
        rw [map_mul, key hyr₁ hk₁, key hyr₂ hk₂, key hyr₃ hk₃, ← map_mul, ← map_mul, htr] }
  refine M.exists_homOver hE' hF' φ' ?_ P' p ?_
  · refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ _ (Etale.isTerminalTop T') _).2
      ((mem_smallEtaleTopology_iff _ _).2 fun x ↦ ?_)
    obtain ⟨y, hy⟩ := hcov x
    have h₁ : ((Etale.isTerminalTop T').from V).left = V.hom :=
      (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Etale.isTerminalTop T').from V))
    exact ⟨V, (Etale.isTerminalTop T').from V, y, ⟨PUnit.unit, ⟨𝟙 V⟩⟩, (congr($h₁ y)).trans hy⟩
  · have h₁ : φ'.app (op R) (E'.map k.op (β U t)) = F'.map k.op (φ'.app _ (β U t)) :=
      NatTrans.naturality_apply φ' k.op (β U t)
    have h₂ := hgR (𝟙 R)
    rw [Category.id_comp, Category.id_comp, Category.id_comp] at h₂
    exact h₁.trans ((congrArg _ ((hφ' U t).trans (congrArg _ ht))).trans h₂)

end AlgebraicGeometry.Scheme
