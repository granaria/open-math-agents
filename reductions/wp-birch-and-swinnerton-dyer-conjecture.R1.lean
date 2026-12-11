import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture

/-!
# Reduction R1 for Strong Birch and Swinnerton-Dyer over Number Fields

Decomposes `OMA.S_wp_birch_and_swinnerton_dyer_conjecture.main` (universe-polymorphic over
`K : Type u`) into four clean `Type 0` pillars:
- `H1`: Mordell-Weil theorem (`Module.Finite ℤ E.Point`),
- `H2`: Hasse-Weil global meromorphic continuation of `E.LSeries`,
- `H3`: Weak BSD rank equality (`meromorphicOrderAt L 1 = Module.finrank ℤ E.Point`),
- `H4`: Strong BSD leading-term formula at `s = 1`.

Inside `main`, we prove:
1. Existence of a free basis and torsion lifts of `E.Point / E.Point_tors` from `H1`.
2. Unconditional finiteness `Finite (sha E)` from nonvanishing of `meromorphicTrailingCoeffAt L 1`
   when `meromorphicOrderAt L 1 = finrank < ⊤` (`Nat.finite_of_card_ne_zero`).
3. Full universe lowering `K : Type u → K₀ := Shrink.{0} K : Type` with ring-isomorphism transport
   for every invariant appearing in strong BSD: `LSeries`, `Point`, `finrank`, `torsion`, `discr`,
   `regulator`, `period`, `tamagawaProduct`, and `sha`.

Local Euler factor invariance (`card_point_variableChange_eq`, `splitPoly_variableChange`,
`localPolynomial_eq_of_isMinimal`, `localEulerFactor_map_eq`, `LFunction_map_eq`) is adapted from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.lean (via LTS Wiki)
-/

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1

open scoped Classical

/-- Mordell-Weil theorem over number fields: the rational point group is finitely generated. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.Finite ℤ E.Point

/-- Hasse-Weil conjecture: the elliptic L-series admits a global meromorphic continuation to ℂ. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Weak Birch and Swinnerton-Dyer conjecture: the order of vanishing at s = 1 equals the rank. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), Meromorphic L → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- Leading-term formula of strong BSD at s = 1 for any meromorphic continuation and lifted basis. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), Meromorphic L → (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    meromorphicOrderAt L 1 = Module.finrank ℤ E.Point →
    ∀ (b : Module.Basis (Fin (Module.finrank ℤ E.Point)) ℤ
        (E.Point ⧸ Submodule.torsion ℤ E.Point))
      (P : Fin (Module.finrank ℤ E.Point) → E.Point),
      (∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i) →
      meromorphicTrailingCoeffAt L 1 =
        ((OMA.S_wp_birch_and_swinnerton_dyer_conjecture.period E *
          OMA.S_wp_birch_and_swinnerton_dyer_conjecture.regulator P *
          Nat.card (OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha E) *
          OMA.S_wp_birch_and_swinnerton_dyer_conjecture.tamagawaProduct E.toProjective /
          (Real.sqrt |(NumberField.discr K : ℝ)| *
            (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)

section Transport

open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open WeierstrassCurve NumberField IsDedekindDomain

private lemma discr_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂) :
    NumberField.discr K₁ = NumberField.discr K₂ :=
  NumberField.discr_eq_discr_of_ringEquiv K₁ e

private lemma heightOne_asIdeal_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (v : HeightOneSpectrum R) :
    (HeightOneSpectrum.equivOfRingEquiv e v).asIdeal = v.asIdeal.map e.toRingHom := by
  change v.asIdeal.comap e.symm.toRingHom = _
  exact Ideal.comap_symm e

private lemma adicValuation_eq_of_ringEquiv {R S F L : Type*}
    [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] [IsFractionRing R F] [IsFractionRing S L]
    (eR : R ≃+* S) (eF : F ≃+* L)
    (he : ∀ a, eF (algebraMap R F a) = algebraMap S L (eR a))
    (v : HeightOneSpectrum R) (x : F) :
    (HeightOneSpectrum.equivOfRingEquiv eR v).valuation L (eF x) = v.valuation F x := by
  classical
  let w := HeightOneSpectrum.equivOfRingEquiv eR v
  let φ : Ideal R ≃* Ideal S :=
    { toFun := Ideal.map eR.toRingHom
      invFun := Ideal.comap eR.toRingHom
      left_inv := fun _ ↦ Ideal.comap_map_of_bijective eR.toRingHom eR.bijective
      right_inv := Ideal.map_comap_eq_self_of_equiv eR
      map_mul' := Ideal.map_mul eR.toRingHom }
  have hv (a : R) : (HeightOneSpectrum.equivOfRingEquiv eR v).intValuation (eR a) = v.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    change w.intValuation (eR a) = v.intValuation a
    rw [w.intValuation_eq_exp_neg_multiplicity ((map_ne_zero_iff eR eR.injective).mpr ha),
      v.intValuation_eq_exp_neg_multiplicity ha]
    have hm := emultiplicity_map_eq φ (a := v.asIdeal) (b := Ideal.span {a})
    change emultiplicity (v.asIdeal.map eR.toRingHom) ((Ideal.span {a}).map eR.toRingHom) = _ at hm
    rw [← heightOne_asIdeal_map, Ideal.map_span, Set.image_singleton] at hm
    change emultiplicity w.asIdeal (Ideal.span {eR a}) = _ at hm
    rw [multiplicity_eq_of_emultiplicity_eq hm]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R x
  simp only [map_div₀, he, HeightOneSpectrum.valuation_of_algebraMap, hv]

private lemma infinitePlace_transport {F L : Type*} [Field F] [Field L] (e : F ≃+* L) :
    ∃ v : InfinitePlace F ≃ InfinitePlace L,
      (∀ w x, v w (e x) = w x) ∧
      (∀ w, (v w).IsReal ↔ w.IsReal) ∧
      (∀ w, InfinitePlace.mk ((v w).embedding.comp e.toRingHom) = w) := by
  let v : InfinitePlace F ≃ InfinitePlace L :=
    { toFun := fun w ↦ InfinitePlace.mk (w.embedding.comp e.symm.toRingHom)
      invFun := fun w ↦ InfinitePlace.mk (w.embedding.comp e.toRingHom)
      left_inv := fun w ↦ InfinitePlace.ext _ _ fun x ↦ by
        simp only [InfinitePlace.apply, RingHom.comp_apply, InfinitePlace.norm_embedding_eq]
        exact congrArg w (e.symm_apply_apply x)
      right_inv := fun w ↦ InfinitePlace.ext _ _ fun x ↦ by
        simp only [InfinitePlace.apply, RingHom.comp_apply, InfinitePlace.norm_embedding_eq]
        exact congrArg w (e.apply_symm_apply x) }
  have hv (w : InfinitePlace F) (x : F) : v w (e x) = w x := by
    change ‖w.embedding (e.symm (e x))‖ = w x
    rw [e.symm_apply_apply, InfinitePlace.norm_embedding_eq]
  have hmk (w : InfinitePlace F) :
      InfinitePlace.mk ((v w).embedding.comp e.toRingHom) = w :=
    InfinitePlace.ext _ _ fun x ↦ (InfinitePlace.norm_embedding_eq _ _).trans (hv w x)
  refine ⟨v, hv, fun w ↦ ⟨?_, ?_⟩, hmk⟩
  · intro hw
    refine ⟨(v w).embedding.comp e.toRingHom, ?_, hmk w⟩
    rw [ComplexEmbedding.isReal_iff] at ⊢
    have H := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)
    exact congrArg (fun f : L →+* ℂ ↦ f.comp e.toRingHom) H
  · intro hw
    refine ⟨w.embedding.comp e.symm.toRingHom, ?_, rfl⟩
    rw [ComplexEmbedding.isReal_iff]
    have H := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw)
    exact congrArg (fun f : F →+* ℂ ↦ f.comp e.symm.toRingHom) H

private lemma absNorm_eq_of_ideal_map {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : 𝓞 F ≃+* 𝓞 L) (I : Ideal (𝓞 F)) :
    (I.map e.toRingHom).absNorm = I.absNorm :=
  (Nat.card_congr (Ideal.quotientEquiv I (I.map e.toRingHom) e rfl).toEquiv).symm

private lemma logHeight₁_map_eq {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃+* L) (x : F) :
    Height.logHeight₁ (e x) = Height.logHeight₁ x := by
  obtain ⟨v, hv, hr, _⟩ := infinitePlace_transport e
  let f : F ≃ₐ[ℚ] L := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ by simp)
  let eR : 𝓞 F ≃+* 𝓞 L := (f.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  let w := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv eR
  let q := ((FinitePlace.equivHeightOneSpectrum (K := F)).trans w).trans
    (FinitePlace.equivHeightOneSpectrum (K := L)).symm
  have hq (p : FinitePlace F) : q p (e x) = p x := by
    let a := FinitePlace.equivHeightOneSpectrum p
    change FinitePlace.equivHeightOneSpectrum.symm (w a) (e x) = p x
    conv_rhs => rw [← FinitePlace.equivHeightOneSpectrum.symm_apply_apply p]
    change FinitePlace.equivHeightOneSpectrum.symm (w a) (e x) =
      FinitePlace.equivHeightOneSpectrum.symm a x
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def]
    have hN : (w a).asIdeal.absNorm = a.asIdeal.absNorm :=
      (congrArg (fun I : Ideal (𝓞 L) ↦ I.absNorm) (heightOne_asIdeal_map eR a)).trans
        (absNorm_eq_of_ideal_map eR a.asIdeal)
    have hval := adicValuation_eq_of_ringEquiv eR e (fun _ ↦ rfl) a x
    change (w a).valuation L (e x) = a.valuation F x at hval
    rw [hval]
    congr
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq]
  congr 1
  · rw [← Equiv.sum_comp v]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hv, InfinitePlace.mult, InfinitePlace.mult, propext (hr p)]
  · rw [← finsum_comp_equiv q]
    exact congrArg finsum (funext fun p ↦ by rw [hq])

private lemma regulator_map_eq {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃+* L) (E : Affine F) {r : ℕ} (P : Fin r → E.Point) :
    letI : Algebra F L := e.toRingHom.toAlgebra
    regulator (E := E.map e.toRingHom)
      (fun i ↦ Affine.Point.baseChange F L (W' := E)
        (P i)) = regulator P := by
  classical
  let _ : Algebra F L := e.toRingHom.toAlgebra
  let f : E.Point →+ (E.map e.toRingHom).Point :=
    Affine.Point.baseChange F L (W' := E)
  have hx (Q : E.Point) : xHeight (f Q) = xHeight Q := by
    cases Q
    · exact rfl
    · exact logHeight₁_map_eq e _
  have hc (Q : E.Point) : canonicalHeight (f Q) = canonicalHeight Q := by
    unfold canonicalHeight
    congr 1
    funext n
    rw [← map_nsmul, hx]
  change regulator (fun i ↦ f (P i)) = regulator P
  simp only [regulator, ← map_add, hc]

private lemma minimal_discr_val_le_of_integral {R F : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F]
    [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve F)
    (C : VariableChange F) (hC : IsIntegral R (C • W)) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation F (C • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation F (W.minimal R).Δ := by
  let D := (W.exists_isMinimal R).choose
  let C' := C * D⁻¹
  have hD : C' • W.minimal R = C • W := by
    change C' • (D • W) = _
    rw [← mul_smul]
    simp [C']
  have hI : IsIntegral R (C' • W.minimal R) := hD.symm ▸ hC
  let _ := hI
  have hm := (inferInstance : IsMinimal R (W.minimal R)).val_Δ_maximal.2 hI
  simp only [one_smul] at hm
  have hle : valuation_Δ_aux R (C' • W.minimal R) ≤
      valuation_Δ_aux R (W.minimal R) := by
    rcases le_total (valuation_Δ_aux R (C' • W.minimal R))
      (valuation_Δ_aux R (W.minimal R)) with h | h
    · exact h
    · exact hm h
  rw [← hD, ← valuation_Δ_aux_eq_of_isIntegral R, ← valuation_Δ_aux_eq_of_isIntegral R]
  exact hle

private lemma isIntegral_map_of_commute {R S F L : Type*} [CommRing R] [CommRing S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] (eR : R →+* S) (eF : F →+* L)
    (he : eF.comp (algebraMap R F) = (algebraMap S L).comp eR)
    {W : WeierstrassCurve F} (h : IsIntegral R W) : IsIntegral S (W.map eF) := by
  obtain ⟨U, rfl⟩ := h.integral
  exact ⟨⟨U.map eR, by simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, he]⟩⟩

private lemma minimal_discr_val_le_of_ringEquiv {R S F L : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] [IsFractionRing R F] [IsFractionRing S L]
    (eR : R ≃+* S) (eF : F ≃+* L)
    (he : ∀ a, eF (algebraMap R F a) = algebraMap S L (eR a))
    (W : WeierstrassCurve F) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation F (W.minimal R).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal S).valuation L ((W.map eF.toRingHom).minimal S).Δ := by
  let C := (W.exists_isMinimal R).choose
  have hi : IsIntegral S ((W.minimal R).map eF.toRingHom) :=
    isIntegral_map_of_commute eR.toRingHom eF.toRingHom (RingHom.ext he) inferInstance
  have hC : (W.minimal R).map eF.toRingHom = C.map eF.toRingHom • W.map eF.toRingHom := by
    change (C • W).map eF.toRingHom = _
    exact (map_variableChange (W := W) (C := C) (φ := eF.toRingHom)).symm
  have hle := minimal_discr_val_le_of_integral (W.map eF.toRingHom) (C.map eF.toRingHom) (hC ▸ hi)
  have heq : HeightOneSpectrum.equivOfRingEquiv eR (IsDiscreteValuationRing.maximalIdeal R) =
      IsDiscreteValuationRing.maximalIdeal S := by
    apply HeightOneSpectrum.ext
    rw [heightOne_asIdeal_map]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eR
  have hv := adicValuation_eq_of_ringEquiv eR eF he (IsDiscreteValuationRing.maximalIdeal R)
    (W.minimal R).Δ
  rw [heq] at hv
  change (IsDiscreteValuationRing.maximalIdeal S).valuation L
    (eF.toRingHom (W.minimal R).Δ) = _ at hv
  rw [← WeierstrassCurve.map_Δ, hC] at hv
  rwa [← hv]

private lemma minimal_discr_val_eq_of_ringEquiv {R S F L : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] [IsFractionRing R F] [IsFractionRing S L]
    (eR : R ≃+* S) (eF : F ≃+* L)
    (he : ∀ a, eF (algebraMap R F a) = algebraMap S L (eR a))
    (W : WeierstrassCurve F) :
    (IsDiscreteValuationRing.maximalIdeal S).valuation L ((W.map eF.toRingHom).minimal S).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation F (W.minimal R).Δ := by
  refine le_antisymm ?_ (minimal_discr_val_le_of_ringEquiv eR eF he W)
  have h_inv (a : S) : eF.symm (algebraMap S L a) = algebraMap R F (eR.symm a) := by
    apply eF.injective
    rw [eF.apply_symm_apply, he, eR.apply_symm_apply]
  have h := minimal_discr_val_le_of_ringEquiv eR.symm eF.symm h_inv (W.map eF.toRingHom)
  have hcomp : eF.symm.toRingHom.comp eF.toRingHom = RingHom.id F :=
    RingHom.ext eF.symm_apply_apply
  rwa [WeierstrassCurve.map_map, hcomp, WeierstrassCurve.map_id] at h

private lemma continuous_of_valued_ringHom {A B Γ : Type*}
    [Ring A] [Ring B] [LinearOrderedCommGroupWithZero Γ]
    [Valued A Γ] [Valued B Γ] (f : A →+* B)
    (hs : Function.Surjective (Valued.v : Valuation A Γ))
    (hf : ∀ a, Valued.v (f a) = (Valued.v : Valuation A Γ) a) : Continuous f := by
  apply (uniformContinuous_of_continuousAt_zero f.toAddMonoidHom ?_).continuous
  simp only [ContinuousAt, map_zero]
  rw [(Valued.hasBasis_nhds_zero A Γ).tendsto_iff (Valued.hasBasis_nhds_zero B Γ)]
  intro γ _
  obtain ⟨a, ha⟩ := hs (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)
  have ha' : (Valued.v : Valuation A Γ) a =
      MonoidWithZeroHom.ValueGroup₀.embedding γ.val := ha
  have hn : (Valued.v (R := A)).restrict a ≠ 0 := by
    intro hz
    have hh := congrArg (fun y ↦ MonoidWithZeroHom.ValueGroup₀.embedding y) hz
    change _ = MonoidWithZeroHom.ValueGroup₀.embedding 0 at hh
    rw [show MonoidWithZeroHom.ValueGroup₀.embedding ((Valued.v (R := A)).restrict a) =
      (Valued.v : Valuation A Γ) a from MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ _,
      ha', map_zero] at hh
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_injective hh)
  refine ⟨Units.mk0 _ hn, trivial, fun b hb ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hb
  change (Valued.v (R := B)).restrict (f b) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, hf, ← ha']
  exact hb

open IsDedekindDomain.HeightOneSpectrum in
open scoped WithZeroTopology in
private lemma adicCompletion_transport {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃+* L)
    (eR : 𝓞 F ≃+* 𝓞 L) (he : ∀ a, e (algebraMap (𝓞 F) F a) = algebraMap (𝓞 L) L (eR a))
    (v : HeightOneSpectrum (𝓞 F)) :
    let w := HeightOneSpectrum.equivOfRingEquiv eR v
    ∃ (eV : v.adicCompletion F ≃+* w.adicCompletion L)
      (eI : v.adicCompletionIntegers F ≃+* w.adicCompletionIntegers L),
      (∀ a, eV (algebraMap F (v.adicCompletion F) a) =
        algebraMap L (w.adicCompletion L) (e a)) ∧
      (∀ a, eV (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) a) =
        algebraMap (w.adicCompletionIntegers L) (w.adicCompletion L) (eI a)) := by
  let w := HeightOneSpectrum.equivOfRingEquiv eR v
  let g := WithVal.congr (v.valuation F) (w.valuation L) e
  have hv := adicValuation_eq_of_ringEquiv eR e he v
  have hg (x : WithVal (v.valuation F)) : Valued.v (g x) = Valued.v x :=
    hv x.ofVal
  have hh (x : WithVal (w.valuation L)) : Valued.v (g.symm x) = Valued.v x := by
    simpa only [g.apply_symm_apply] using (hg (g.symm x)).symm
  have hsurjF : Function.Surjective (Valued.v : Valuation (WithVal (v.valuation F)) _) :=
    (v.valuation_surjective F).comp (WithVal.equiv _).surjective
  have hsurjL : Function.Surjective (Valued.v : Valuation (WithVal (w.valuation L)) _) :=
    (w.valuation_surjective L).comp (WithVal.equiv _).surjective
  have hc := continuous_of_valued_ringHom g.toRingHom hsurjF hg
  have hc' := continuous_of_valued_ringHom g.symm.toRingHom hsurjL hh
  let G := UniformSpace.Completion.mapRingEquiv g hc hc'
  let eV := (adicCompletion.equiv F v).trans (G.trans (adicCompletion.equiv L w).symm)
  have hG (x : WithVal (v.valuation F)) :
      G (x : (v.valuation F).Completion) = (g x : (w.valuation L).Completion) :=
    UniformSpace.Completion.mapRingHom_coe hc x
  have heV (a : F) : eV (algebraMap F (v.adicCompletion F) a) =
      algebraMap L (w.adicCompletion L) (e a) := by
    apply adicCompletion.ext
    exact hG (WithVal.toVal _ a)
  have hcont : Continuous eV :=
    (adicCompletion.continuous_ofCompletion L w).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion F v))
  have hvF := Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective F v)
  have hvL := Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective L w)
  have hval (x : v.adicCompletion F) : Valued.v (eV x) = Valued.v x := by
    apply congrFun ((denseRange_algebraMap F v).equalizer (hvL.comp hcont) hvF ?_) x
    funext a
    change Valued.v (eV (algebraMap F (v.adicCompletion F) a)) =
      Valued.v (algebraMap F (v.adicCompletion F) a)
    rw [heV]
    exact (valuedAdicCompletion_eq_valuation' (v := w) (e a)).trans
      ((hv a).trans (valuedAdicCompletion_eq_valuation' (v := v) a).symm)
  have hm (x : v.adicCompletion F) :
      eV x ∈ w.adicCompletionIntegers L ↔ x ∈ v.adicCompletionIntegers F := by
    rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers, hval]
  let eI : v.adicCompletionIntegers F ≃+* w.adicCompletionIntegers L :=
    { toFun := fun a ↦ ⟨eV a, (hm a).2 a.property⟩
      invFun := fun a ↦ ⟨eV.symm a, (hm _).1 (by simpa only [eV.apply_symm_apply] using a.property)⟩
      left_inv := fun a ↦ Subtype.ext (eV.symm_apply_apply a)
      right_inv := fun a ↦ Subtype.ext (eV.apply_symm_apply a)
      map_mul' := fun a b ↦ Subtype.ext (eV.map_mul a b)
      map_add' := fun a b ↦ Subtype.ext (eV.map_add a b) }
  exact ⟨eV, eI, heV, fun _ ↦ rfl⟩

private lemma complex_integral_map_conj (W : WeierstrassCurve ℂ) :
    (∫ x : ℂ, ‖(W.map (starRingEnd ℂ)).Ψ₂Sq.eval x‖⁻¹) =
      ∫ x : ℂ, ‖W.Ψ₂Sq.eval x‖⁻¹ := by
  have hm : MeasureTheory.MeasurePreserving Complex.conjCLE :=
    Complex.conjLIE.measurePreserving
  have hi := hm.integral_comp Complex.conjCLE.toHomeomorph.measurableEmbedding
    (fun x : ℂ ↦ ‖(W.map (starRingEnd ℂ)).Ψ₂Sq.eval x‖⁻¹)
  rw [← hi]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [map_Ψ₂Sq]
  change ‖(W.Ψ₂Sq.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) x)‖⁻¹ = _
  rw [Polynomial.eval_map_apply, Complex.norm_conj]

private lemma infinitePeriodFactor_map_eq {F L : Type*} [Field F] [Field L]
    (e : F ≃+* L) (E : WeierstrassCurve F)
    (v : InfinitePlace F) (w : InfinitePlace L)
    (hr : w.IsReal ↔ v.IsReal)
    (he : InfinitePlace.mk (w.embedding.comp e.toRingHom) = v) :
    (if h : w.IsReal then
      2 * ∫ x : ℝ, (Real.sqrt (((E.map e.toRingHom).map
        (InfinitePlace.embedding_of_isReal h)).Ψ₂Sq.eval x))⁻¹
    else 4 * ∫ x : ℂ, ‖((E.map e.toRingHom).map w.embedding).Ψ₂Sq.eval x‖⁻¹) =
    (if h : v.IsReal then
      2 * ∫ x : ℝ, (Real.sqrt ((E.map
        (InfinitePlace.embedding_of_isReal h)).Ψ₂Sq.eval x))⁻¹
    else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹) := by
  have hmk : InfinitePlace.mk v.embedding =
      InfinitePlace.mk (w.embedding.comp e.toRingHom) :=
    (InfinitePlace.mk_embedding v).trans he.symm
  have hchoices := InfinitePlace.mk_eq_iff.mp hmk
  by_cases hv : v.IsReal
  · have hw := hr.mpr hv
    have hc := InfinitePlace.conjugate_embedding_eq_of_isReal hv
    rw [hc, or_self] at hchoices
    have hf : (InfinitePlace.embedding_of_isReal hw).comp e.toRingHom =
        InfinitePlace.embedding_of_isReal hv := by
      ext1 x
      apply Complex.ofReal_injective
      change ((InfinitePlace.embedding_of_isReal hw (e x) : ℝ) : ℂ) =
        ((InfinitePlace.embedding_of_isReal hv x : ℝ) : ℂ)
      rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
      exact (DFunLike.congr_fun hchoices x).symm
    rw [dif_pos hw, dif_pos hv, WeierstrassCurve.map_map, hf]
  · have hw : ¬w.IsReal := fun h ↦ hv (hr.mp h)
    rw [dif_neg hw, dif_neg hv, WeierstrassCurve.map_map]
    rcases hchoices with h | h
    · rw [← h]
    · rw [← h]
      change 4 * (∫ x : ℂ, ‖(E.map ((starRingEnd ℂ).comp v.embedding)).Ψ₂Sq.eval x‖⁻¹) = _
      rw [← WeierstrassCurve.map_map, complex_integral_map_conj]

private lemma period_map_eq_of_local {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃+* L) (E : Affine F)
    (eR : 𝓞 F ≃+* 𝓞 L)
    (hval : ∀ v : HeightOneSpectrum (𝓞 F),
      let w := HeightOneSpectrum.equivOfRingEquiv eR v
      let S := w.adicCompletionIntegers L
      let R := v.adicCompletionIntegers F
      (IsDiscreteValuationRing.maximalIdeal S).valuation (w.adicCompletion L)
        ((((E.map e.toRingHom)⁄(w.adicCompletion L)).minimal S).Δ) =
      (IsDiscreteValuationRing.maximalIdeal R).valuation (v.adicCompletion F)
        (((E⁄(v.adicCompletion F)).minimal R).Δ)) :
    period (E.map e.toRingHom) = period E := by
  obtain ⟨v, _, hr, he⟩ := infinitePlace_transport e
  let f : F ≃ₐ[ℚ] L := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ by simp)
  have hn : Algebra.norm ℚ (E.map e.toRingHom).Δ = Algebra.norm ℚ E.Δ := by
    rw [WeierstrassCurve.map_Δ]
    exact Algebra.norm_eq_of_algEquiv f E.Δ
  let φ : Ideal (𝓞 F) ≃* Ideal (𝓞 L) :=
    { toFun := Ideal.map eR.toRingHom
      invFun := Ideal.comap eR.toRingHom
      left_inv := fun _ ↦ Ideal.comap_map_of_bijective eR.toRingHom eR.bijective
      right_inv := Ideal.map_comap_eq_self_of_equiv eR
      map_mul' := Ideal.map_mul eR.toRingHom }
  let a := fun p : HeightOneSpectrum (𝓞 F) ↦ p.asIdeal ^
    (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (p.adicCompletionIntegers F)).valuation
      (p.adicCompletion F) ((E⁄(p.adicCompletion F)).minimal (p.adicCompletionIntegers F)).Δ)).toNat
  let b := fun p : HeightOneSpectrum (𝓞 L) ↦ p.asIdeal ^
    (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (p.adicCompletionIntegers L)).valuation
      (p.adicCompletion L) (((E.map e.toRingHom)⁄(p.adicCompletion L)).minimal
        (p.adicCompletionIntegers L)).Δ)).toNat
  let w := HeightOneSpectrum.equivOfRingEquiv eR
  have hab (p : HeightOneSpectrum (𝓞 F)) : b (w p) = φ (a p) := by
    unfold a b
    rw [hval p, map_pow, heightOne_asIdeal_map]
    rfl
  have hprod : (∏ᶠ p, b p) = φ (∏ᶠ p, a p) := by
    rw [φ.map_finprod, ← finprod_comp_equiv w]
    exact congrArg finprod (funext hab)
  have hnorm : (∏ᶠ p, b p).absNorm = (∏ᶠ p, a p).absNorm := by
    rw [hprod]
    exact absNorm_eq_of_ideal_map eR _
  unfold period
  change (|(Algebra.norm ℚ (E.map e.toRingHom).Δ : ℝ)| / (∏ᶠ p, b p).absNorm) ^
      (1 / 12 : ℝ) * _ =
    (|(Algebra.norm ℚ E.Δ : ℝ)| / (∏ᶠ p, a p).absNorm) ^ (1 / 12 : ℝ) * _
  rw [hn, hnorm]
  congr 1
  rw [← Equiv.prod_comp v]
  exact Finset.prod_congr rfl fun p _ ↦ infinitePeriodFactor_map_eq e E p (v p) (hr p) (he p)

private lemma period_map_eq {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃+* L) (E : Affine F) :
    period (E.map e.toRingHom) = period E := by
  let f : F ≃ₐ[ℚ] L := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ by simp)
  let eR : 𝓞 F ≃+* 𝓞 L := (f.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  apply period_map_eq_of_local e E eR
  intro v
  let w := HeightOneSpectrum.equivOfRingEquiv eR v
  obtain ⟨eV, eI, hV, hI⟩ := adicCompletion_transport e eR (fun _ ↦ rfl) v
  have hm : (E⁄(v.adicCompletion F)).map eV.toRingHom =
      (E.map e.toRingHom)⁄(w.adicCompletion L) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg E.map (RingHom.ext hV)
  simpa only [hm] using minimal_discr_val_eq_of_ringEquiv eI eV hI (E⁄(v.adicCompletion F))

private lemma card_coset_range_eq {A B : Type*} [Add A] [Add B]
    (e : A ≃+ B) (s : Set A) (t : Set B) (h : e '' s = t) :
    Nat.card (Set.range fun a : A ↦ (a + ·) '' s) =
      Nat.card (Set.range fun b : B ↦ (b + ·) '' t) := by
  have he (a : A) : e '' ((a + ·) '' s) = (e a + ·) '' t := by
    rw [← h, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ ↦ map_add e a x
  let f : (Set.range fun a : A ↦ (a + ·) '' s) →
      (Set.range fun b : B ↦ (b + ·) '' t) := fun c ↦
    ⟨e '' c.val, by obtain ⟨a, ha⟩ := c.property; exact ⟨e a, (he a).symm.trans (congrArg (Set.image e) ha)⟩⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro c d hcd
    exact Subtype.ext (Set.image_injective.mpr e.injective (congrArg Subtype.val hcd))
  · rintro ⟨_, b, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨⟨_, ⟨a, rfl⟩⟩, Subtype.ext (he a)⟩

open scoped WeierstrassCurve.Projective in
private lemma projectivePoint_transport {F L : Type*} [Field F] [Field L]
    (e : F ≃+* L) (W : Projective F) :
    ∃ g : W.Point ≃+ (W.map e.toRingHom).Point,
      ∀ (P : W.Point) (q : Fin 3 → F), P.point = ⟦q⟧ →
        (g P).point = ⟦e.toRingHom ∘ q⟧ := by
  classical
  let qmap := fun (q : Fin 3 → F) ↦ e.toRingHom ∘ q
  let qinv := fun (q : Fin 3 → L) ↦ e.symm.toRingHom ∘ q
  have hf {p q : Fin 3 → F} (h : p ≈ q) : qmap p ≈ qmap q := by
    obtain ⟨u, rfl⟩ := h
    refine ⟨Units.map e.toRingHom u, ?_⟩
    exact (Projective.comp_smul e.toRingHom q (u : F)).symm
  have hi {p q : Fin 3 → L} (h : p ≈ q) : qinv p ≈ qinv q := by
    obtain ⟨u, rfl⟩ := h
    refine ⟨Units.map e.symm.toRingHom u, ?_⟩
    exact (Projective.comp_smul e.symm.toRingHom q (u : L)).symm
  let c : Projective.PointClass F ≃ Projective.PointClass L :=
    { toFun := Quotient.map qmap (@hf)
      invFun := Quotient.map qinv (@hi)
      left_inv := fun p ↦ Quotient.inductionOn p fun q ↦
        congrArg Quotient.mk'' (funext fun x ↦ e.symm_apply_apply (q x))
      right_inv := fun p ↦ Quotient.inductionOn p fun q ↦
        congrArg Quotient.mk'' (funext fun x ↦ e.apply_symm_apply (q x)) }
  have hn (p : Projective.PointClass F) :
      (W.map e.toRingHom).NonsingularLift (c p) ↔ W.NonsingularLift p := by
    induction p using Quotient.inductionOn with
    | _ q => exact W.map_nonsingular e.injective q
  let g : W.Point ≃+ (W.map e.toRingHom).Point :=
    { toFun := fun p ↦ ⟨(hn p.point).mpr p.nonsingular⟩
      invFun := fun p ↦ ⟨(hn (c.symm p.point)).mp (by simpa only [c.apply_symm_apply] using p.nonsingular)⟩
      left_inv := fun p ↦ Projective.Point.ext (c.symm_apply_apply p.point)
      right_inv := fun p ↦ Projective.Point.ext (c.apply_symm_apply p.point)
      map_add' := by
        rintro @⟨⟨p⟩, hp⟩ @⟨⟨q⟩, hq⟩
        apply Projective.Point.ext
        change c (W.addMap ⟦p⟧ ⟦q⟧) = (W.map e.toRingHom).addMap ⟦qmap p⟧ ⟦qmap q⟧
        rw [Projective.addMap_eq, Projective.addMap_eq]
        exact congrArg Quotient.mk'' (Projective.map_add e.toRingHom hp hq).symm }
  refine ⟨g, ?_⟩
  intro P q h
  change c P.point = _
  rw [h]
  rfl

private lemma tamagawaNumber_map_eq {R S F L : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] [IsFractionRing R F] [IsFractionRing S L]
    (eR : R ≃+* S) (eF : F ≃+* L)
    (he : ∀ a, eF (algebraMap R F a) = algebraMap S L (eR a))
    (W : Projective R) :
    tamagawaNumber (V := L) (W.map eR.toRingHom).toProjective = tamagawaNumber (V := F) W := by
  classical
  have hW : (W⁄F).map eF.toRingHom = (W.map eR.toRingHom)⁄L := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext he)
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map eR.toRingHom :=
    (IsLocalRing.map_ringEquiv_maximalIdeal eR).symm
  let eκ : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
    Ideal.quotientEquiv (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) eR hmax
  have hκ (a : R) : eκ (IsLocalRing.residue R a) = IsLocalRing.residue S (eR a) := rfl
  have hWκ : (W.map (IsLocalRing.residue R)).map eκ.toRingHom =
      (W.map eR.toRingHom).map (IsLocalRing.residue S) := by
    simp only [WeierstrassCurve.map_map]
    exact congrArg W.map (show eκ.toRingHom.comp (IsLocalRing.residue R) =
      (IsLocalRing.residue S).comp eR.toRingHom from RingHom.ext hκ)
  obtain ⟨g, hg⟩ := projectivePoint_transport eF (W⁄F)
  unfold tamagawaNumber
  rw [← hW]
  symm
  apply card_coset_range_eq g
  ext p
  constructor
  · rintro ⟨q, ⟨a, ha, hns⟩, rfl⟩
    refine ⟨eR ∘ a, ?_, ?_⟩
    · rw [hg _ _ ha]
      exact congrArg Quotient.mk'' (funext fun i ↦ he (a i))
    · have hcoords : IsLocalRing.residue S ∘ (eR ∘ a) =
          eκ.toRingHom ∘ (IsLocalRing.residue R ∘ a) := funext fun i ↦ (hκ (a i)).symm
      change ((W.map eR.toRingHom).map (IsLocalRing.residue S)).Nonsingular
        (IsLocalRing.residue S ∘ (eR ∘ a))
      rw [← hWκ, hcoords]
      exact ((W.map (IsLocalRing.residue R)).map_nonsingular eκ.injective _).mpr hns
  · rintro ⟨a, ha, hns⟩
    let b := eR.symm ∘ a
    obtain ⟨q, rfl⟩ := g.surjective p
    have hh : (g q).point = ⟦(eF.toRingHom ∘ (algebraMap R F ∘ b))⟧ := by
      rw [ha]
      exact congrArg Quotient.mk'' (funext fun i ↦
        by
          change algebraMap S L (a i) = eF (algebraMap R F (b i))
          simpa only [b, Function.comp_apply, RingEquiv.apply_symm_apply] using (he (b i)).symm)
    refine ⟨q, ⟨b, ?_, ?_⟩, rfl⟩
    · have hq : (W⁄F).toProjective.Nonsingular (algebraMap R F ∘ b) := by
        have hN := (g q).nonsingular
        rw [hh] at hN
        exact ((W⁄F).toProjective.map_nonsingular eF.injective _).mp hN
      let p₀ : (W⁄F).toProjective.Point :=
        ⟨(show (W⁄F).toProjective.NonsingularLift ⟦algebraMap R F ∘ b⟧ from hq)⟩
      have hq' : q = p₀ :=
        g.injective (Projective.Point.ext (hh.trans (hg p₀ _ rfl).symm))
      exact congrArg Projective.Point.point hq'
    · apply ((W.map (IsLocalRing.residue R)).map_nonsingular eκ.injective _).mp
      have hcoords : eκ.toRingHom ∘ (IsLocalRing.residue R ∘ b) = IsLocalRing.residue S ∘ a :=
        funext fun i ↦ (hκ (b i)).trans (congrArg (IsLocalRing.residue S) (eR.apply_symm_apply (a i)))
      change ((W.map (IsLocalRing.residue R)).map eκ.toRingHom).Nonsingular
        (eκ.toRingHom ∘ (IsLocalRing.residue R ∘ b))
      rwa [hWκ, hcoords]

private lemma variableChange_poly_eval {F : Type*} [Field F] (W : Affine F)
    (C : VariableChange F) (x y : F) :
    let u : F := C.u
    let X := u ^ 2 * x + C.r
    let Y := u ^ 3 * y + u ^ 2 * C.s * x + C.t
    W.polynomial.evalEval X Y = u ^ 6 * (C • W).toAffine.polynomial.evalEval x y ∧
    W.polynomialY.evalEval X Y = u ^ 3 * (C • W).toAffine.polynomialY.evalEval x y ∧
    W.polynomialX.evalEval X Y =
      u ^ 4 * (C • W).toAffine.polynomialX.evalEval x y -
        C.s * (u ^ 3 * (C • W).toAffine.polynomialY.evalEval x y) := by
  dsimp only
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.evalEval_polynomial, Affine.evalEval_polynomialY,
    Affine.evalEval_polynomialX, variableChange_def, Units.val_inv_eq_inv_val]
  constructor
  · field_simp [hu]; ring
  · constructor <;> field_simp [hu] <;> ring

private lemma affine_nonsingular_of_variableChange {F : Type*} [Field F] (W : Affine F)
    (C : VariableChange F) (x y : F) :
    W.Nonsingular ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
      (C • W).toAffine.Nonsingular x y := by
  obtain ⟨h, hy, hx⟩ := variableChange_poly_eval W C x y
  unfold Affine.Nonsingular Affine.Equation
  rw [h, hy, hx]
  simp only [mul_eq_zero, pow_ne_zero _ C.u.ne_zero, false_or, ne_eq]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    by_contra! hzero
    rcases hzero with ⟨hX, hY⟩
    simp only [hX, hY, mul_zero, sub_zero, not_true_eq_false, or_self] at h
  · rintro ⟨he, hX | hY⟩
    · refine ⟨he, ?_⟩
      by_cases hY : (C • W).toAffine.polynomialY.evalEval x y = 0
      · left
        simpa only [hY, mul_zero, sub_zero, ne_eq, mul_eq_zero,
          pow_ne_zero _ C.u.ne_zero, false_or] using hX
      · exact Or.inr hY
    · exact ⟨he, Or.inr hY⟩

private lemma affine_negY_variableChange {F : Type*} [Field F] (W : Affine F)
    (C : VariableChange F) (x y : F) :
    let u : F := C.u
    let X := u ^ 2 * x + C.r
    let Y := u ^ 3 * y + u ^ 2 * C.s * x + C.t
    W.negY X Y = u ^ 3 * (C • W).toAffine.negY x y + u ^ 2 * C.s * x + C.t := by
  dsimp only
  simp only [Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [C.u.ne_zero]; ring

private lemma affine_slope_variableChange {F : Type*} [Field F] [DecidableEq F] (W : Affine F)
    (C : VariableChange F) (x₁ x₂ y₁ y₂ : F)
    (hN : (C • W).toAffine.Nonsingular x₁ y₁)
    (hM : (C • W).toAffine.Nonsingular x₂ y₂)
    (h : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    let u : F := C.u
    let X := fun x ↦ u ^ 2 * x + C.r
    let Y := fun x y ↦ u ^ 3 * y + u ^ 2 * C.s * x + C.t
    W.slope (X x₁) (X x₂) (Y x₁ y₁) (Y x₂ y₂) =
      u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  let u : F := C.u
  let X := fun x : F ↦ u ^ 2 * x + C.r
  let Y := fun x y : F ↦ u ^ 3 * y + u ^ 2 * C.s * x + C.t
  let U := (C • W).toAffine
  change W.slope (X x₁) (X x₂) (Y x₁ y₁) (Y x₂ y₂) = u * U.slope x₁ x₂ y₁ y₂ + C.s
  have hu : u ≠ 0 := C.u.ne_zero
  have hXi : Function.Injective X := fun _ _ hab ↦
    mul_left_cancel₀ (pow_ne_zero _ hu) (add_right_cancel hab)
  have hYi (x : F) : Function.Injective (Y x) := fun _ _ hab ↦
    mul_left_cancel₀ (pow_ne_zero _ hu) (add_right_cancel (add_right_cancel hab))
  by_cases hx : x₁ = x₂
  · subst x₂
    have hy : y₁ ≠ U.negY x₁ y₂ := fun h' ↦ h ⟨rfl, h'⟩
    have hy' : Y x₁ y₁ ≠ W.negY (X x₁) (Y x₁ y₂) := by
      rw [affine_negY_variableChange]
      exact fun he ↦ hy (hYi x₁ he)
    have hD : U.polynomialY.evalEval x₁ y₁ ≠ 0 := by
      have hy₂ := Affine.Y_eq_of_Y_ne hN.left hM.left rfl hy
      rw [← hy₂] at hy
      rw [Affine.evalEval_polynomialY]
      intro hz
      apply hy
      unfold Affine.negY
      linear_combination hz
    obtain ⟨_, hy₁, hx₁⟩ := variableChange_poly_eval W C x₁ y₁
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy', Affine.slope_of_Y_ne_eq_evalEval rfl hy, hx₁, hy₁]
    dsimp only [U, u] at hD ⊢
    field_simp [C.u.ne_zero, hD]; ring
  · rw [Affine.slope_of_X_ne (fun he ↦ hx (hXi he)), Affine.slope_of_X_ne hx]
    have hX : X x₁ - X x₂ = u ^ 2 * (x₁ - x₂) := by dsimp [X]; ring
    rw [hX]
    dsimp [Y]
    dsimp only [u] at ⊢
    field_simp [C.u.ne_zero, sub_ne_zero.mpr hx]; ring

private lemma affine_add_formula_variableChange {F : Type*} [Field F] (W : Affine F)
    (C : VariableChange F) (x₁ x₂ y₁ m : F) :
    let u : F := C.u
    let X := fun x ↦ u ^ 2 * x + C.r
    let Y := fun x y ↦ u ^ 3 * y + u ^ 2 * C.s * x + C.t
    let U := (C • W).toAffine
    W.addX (X x₁) (X x₂) (u * m + C.s) = X (U.addX x₁ x₂ m) ∧
    W.addY (X x₁) (X x₂) (Y x₁ y₁) (u * m + C.s) =
      Y (U.addX x₁ x₂ m) (U.addY x₁ x₂ y₁ m) := by
  dsimp only
  have hX :
      W.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * m + C.s) =
      (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ m + C.r := by
    simp only [Affine.addX, variableChange_def, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]; ring
  refine ⟨hX, ?_⟩
  simp only [Affine.addY, Affine.negAddY, hX]
  simp only [Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [C.u.ne_zero]; ring

private lemma affinePoint_variableChange {F : Type*} [Field F] (W : Affine F)
    (C : VariableChange F) :
    ∃ g : (C • W).toAffine.Point ≃+ W.Point,
      g 0 = 0 ∧
      ∀ (x y : F) (h : (C • W).toAffine.Nonsingular x y),
        g (Affine.Point.some x y h) =
          Affine.Point.some _ _ ((affine_nonsingular_of_variableChange W C x y).mpr h) := by
  classical
  let u : F := C.u
  let X := fun x : F ↦ u ^ 2 * x + C.r
  let Y := fun x y : F ↦ u ^ 3 * y + u ^ 2 * C.s * x + C.t
  let U := (C • W).toAffine
  have hu : u ≠ 0 := C.u.ne_zero
  have hXi : Function.Injective X := fun _ _ hab ↦
    mul_left_cancel₀ (pow_ne_zero _ hu) (add_right_cancel hab)
  have hYi (x : F) : Function.Injective (Y x) := fun _ _ hab ↦
    mul_left_cancel₀ (pow_ne_zero _ hu) (add_right_cancel (add_right_cancel hab))
  let f : U.Point → W.Point := fun p ↦ match p with
    | .zero => .zero
    | .some x y h => .some (X x) (Y x y) ((affine_nonsingular_of_variableChange W C x y).mpr h)
  have hsome (x y) (h : U.Nonsingular x y) :
      f (.some x y h) = .some (X x) (Y x y)
        ((affine_nonsingular_of_variableChange W C x y).mpr h) := rfl
  have hf : Function.Bijective f := by
    constructor
    · intro p q hpq
      cases p with
      | zero => cases q <;> first | rfl | contradiction
      | some x y h =>
        cases q with
        | zero => contradiction
        | some a b k =>
          rw [hsome x y h, hsome a b k] at hpq
          obtain rfl := hXi (Affine.Point.some.inj hpq).1
          obtain rfl := hYi x (Affine.Point.some.inj hpq).2
          rfl
    · intro p
      cases p with
      | zero => exact ⟨0, rfl⟩
      | some a b hp =>
        let x := (a - C.r) / u ^ 2
        let y := (b - u ^ 2 * C.s * x - C.t) / u ^ 3
        have hx : X x = a := by
          unfold X x
          rw [mul_comm (u ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ hu), sub_add_cancel]
        have hy : Y x y = b := by
          unfold Y y
          rw [mul_comm (u ^ 3), div_mul_cancel₀ _ (pow_ne_zero _ hu)]
          ring
        have hh : U.Nonsingular x y := (affine_nonsingular_of_variableChange W C x y).mp
          (show W.Nonsingular (X x) (Y x y) by rwa [hx, hy])
        exact ⟨.some x y hh, by rw [hsome x y hh]; simp [hx, hy]⟩
  let g : U.Point ≃+ W.Point :=
    { toEquiv := Equiv.ofBijective f hf
      map_add' := by
        intro p q
        change f (p + q) = f p + f q
        cases p with
        | zero => exact (zero_add _).symm
        | some x₁ y₁ h₁ =>
          cases q with
          | zero => exact (add_zero _).symm
          | some x₂ y₂ h₂ =>
            have hneg : W.negY (X x₂) (Y x₂ y₂) = Y x₂ (U.negY x₂ y₂) :=
              affine_negY_variableChange W C x₂ y₂
            rw [hsome x₁ y₁ h₁, hsome x₂ y₂ h₂]
            by_cases h : x₁ = x₂ ∧ y₁ = U.negY x₂ y₂
            · rcases h with ⟨rfl, hy⟩
              rw [Affine.Point.add_of_Y_eq rfl hy, Affine.Point.add_of_Y_eq rfl (by rw [hneg, hy])]
              rfl
            · have h' : ¬(X x₁ = X x₂ ∧ Y x₁ y₁ = W.negY (X x₂) (Y x₂ y₂)) := by
                rintro ⟨hxx, hyy⟩
                obtain rfl := hXi hxx
                rw [hneg] at hyy
                exact h ⟨rfl, hYi _ hyy⟩
              rw [Affine.Point.add_some h, Affine.Point.add_some h', hsome _ _ (Affine.nonsingular_add h₁ h₂ h)]
              have hs := affine_slope_variableChange W C x₁ x₂ y₁ y₂ h₁ h₂ h
              change W.slope (X x₁) (X x₂) (Y x₁ y₁) (Y x₂ y₂) =
                u * U.slope x₁ x₂ y₁ y₂ + C.s at hs
              rw [Affine.Point.some.injEq]
              exact hs.symm ▸ (And.imp Eq.symm Eq.symm
                (affine_add_formula_variableChange W C x₁ x₂ y₁ (U.slope x₁ x₂ y₁ y₂))) }
  exact ⟨g, rfl, hsome⟩

private lemma projective_nonsingular_of_variableChange {F : Type*} [Field F]
    (W : Projective F) (C : VariableChange F) (p : Fin 3 → F) :
    let u : F := C.u
    let T : Fin 3 → F :=
      ![u ^ 2 * p 0 + C.r * p 2, u ^ 3 * p 1 + u ^ 2 * C.s * p 0 + C.t * p 2, p 2]
    W.Nonsingular T ↔ (C • W).toProjective.Nonsingular p := by
  let u : F := C.u
  let T : Fin 3 → F :=
    ![u ^ 2 * p 0 + C.r * p 2, u ^ 3 * p 1 + u ^ 2 * C.s * p 0 + C.t * p 2, p 2]
  change W.Nonsingular T ↔ (C • W).toProjective.Nonsingular p
  have hu : u ≠ 0 := C.u.ne_zero
  have hz : T 2 = p 2 := rfl
  by_cases hp : p 2 = 0
  · have hzero (D : Projective F) (q : Fin 3 → F) (hq : q 2 = 0) :
        D.Nonsingular q ↔ q 0 = 0 ∧ q 1 ≠ 0 := by
      refine ⟨fun h ↦ ⟨Projective.X_eq_zero_of_Z_eq_zero h.left hq,
        Projective.Y_ne_zero_of_Z_eq_zero h hq⟩, ?_⟩
      rintro ⟨hx, hy⟩
      rw [Projective.nonsingular_of_Z_eq_zero hq, Projective.equation_of_Z_eq_zero hq]
      simp [hx, hy]
    rw [hzero _ T (hz.trans hp), hzero _ p hp]
    change (u ^ 2 * p 0 + C.r * p 2 = 0 ∧
      u ^ 3 * p 1 + u ^ 2 * C.s * p 0 + C.t * p 2 ≠ 0) ↔ _
    simp only [hp, mul_zero, add_zero, mul_eq_zero, pow_ne_zero _ hu, false_or]
    exact and_congr_right (fun h ↦ by simp [h, hu])
  · rw [Projective.nonsingular_of_Z_ne_zero (show T 2 ≠ 0 from hp),
      Projective.nonsingular_of_Z_ne_zero hp]
    have hx : T 0 / T 2 = u ^ 2 * (p 0 / p 2) + C.r := by
      change (u ^ 2 * p 0 + C.r * p 2) / p 2 = _
      field_simp [hp]
    have hy : T 1 / T 2 = u ^ 3 * (p 1 / p 2) + u ^ 2 * C.s * (p 0 / p 2) + C.t := by
      change (u ^ 3 * p 1 + u ^ 2 * C.s * p 0 + C.t * p 2) / p 2 = _
      field_simp [hp]
    rw [hx, hy]
    exact affine_nonsingular_of_variableChange W.toAffine C _ _

private lemma projectivePoint_variableChange {F : Type*} [Field F] (W : Projective F)
    (C : VariableChange F) :
    let u : F := C.u
    let T := fun p : Fin 3 → F ↦
      ![u ^ 2 * p 0 + C.r * p 2, u ^ 3 * p 1 + u ^ 2 * C.s * p 0 + C.t * p 2, p 2]
    ∃ g : (C • W).toProjective.Point ≃+ W.Point,
      ∀ p : (C • W).toProjective.Point, ∀ q : Fin 3 → F,
        p.point = ⟦q⟧ → (g p).point = ⟦T q⟧ := by
  classical
  let u : F := C.u
  let T := fun p : Fin 3 → F ↦
    ![u ^ 2 * p 0 + C.r * p 2, u ^ 3 * p 1 + u ^ 2 * C.s * p 0 + C.t * p 2, p 2]
  let U := (C • W).toProjective
  obtain ⟨a, ha0, ha⟩ := affinePoint_variableChange W.toAffine C
  let uA := Projective.Point.toAffineAddEquiv U
  let wA := Projective.Point.toAffineAddEquiv W
  let g := uA.trans (a.trans wA.symm)
  refine ⟨g, ?_⟩
  intro p q hp
  have hn : U.NonsingularLift ⟦q⟧ := hp ▸ p.nonsingular
  have hT : W.NonsingularLift ⟦T q⟧ :=
    (projective_nonsingular_of_variableChange W C q).mpr hn
  have hpeq : p = ⟨hn⟩ := Projective.Point.ext hp
  suffices hh : g (⟨hn⟩ : U.Point) = (⟨hT⟩ : W.Point) by
    exact congrArg Projective.Point.point ((congrArg g hpeq).trans hh)
  apply wA.injective
  change wA (wA.symm (a (uA ⟨hn⟩))) = _
  rw [wA.apply_symm_apply]
  change a (Projective.Point.toAffineLift (⟨hn⟩ : U.Point)) =
    Projective.Point.toAffineLift (⟨hT⟩ : W.Point)
  by_cases hz : q 2 = 0
  · rw [Projective.Point.toAffineLift_of_Z_eq_zero hn hz,
      Projective.Point.toAffineLift_of_Z_eq_zero hT (show T q 2 = 0 from hz), ha0]
  · have hx : T q 0 / T q 2 = u ^ 2 * (q 0 / q 2) + C.r := by
      change (u ^ 2 * q 0 + C.r * q 2) / q 2 = _
      field_simp [hz]
    have hy : T q 1 / T q 2 = u ^ 3 * (q 1 / q 2) + u ^ 2 * C.s * (q 0 / q 2) + C.t := by
      change (u ^ 3 * q 1 + u ^ 2 * C.s * q 0 + C.t * q 2) / q 2 = _
      field_simp [hz]
    rw [Projective.Point.toAffineLift_of_Z_ne_zero hz,
      Projective.Point.toAffineLift_of_Z_ne_zero (show T q 2 ≠ 0 from hz)]
    rw [ha _ _ ((Projective.nonsingular_of_Z_ne_zero hz).mp hn)]
    rw [Affine.Point.some.injEq]
    exact ⟨hx.symm, hy.symm⟩

private lemma tamagawaNumber_variableChange_eq {R F : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (W : Projective R) (C : VariableChange R) :
    tamagawaNumber (V := F) (C • W).toProjective = tamagawaNumber (V := F) W := by
  classical
  let U := (C • W).toProjective
  let j := algebraMap R F
  let k := IsLocalRing.residue R
  let u : R := C.u
  let T := fun p : Fin 3 → R ↦
    ![u ^ 2 * p 0 + C.r * p 2, u ^ 3 * p 1 + u ^ 2 * C.s * p 0 + C.t * p 2, p 2]
  let TF := fun p : Fin 3 → F ↦ ![(j u) ^ 2 * p 0 + j C.r * p 2,
    (j u) ^ 3 * p 1 + (j u) ^ 2 * j C.s * p 0 + j C.t * p 2, p 2]
  let Tκ := fun p : Fin 3 → IsLocalRing.ResidueField R ↦ ![(k u) ^ 2 * p 0 + k C.r * p 2,
    (k u) ^ 3 * p 1 + (k u) ^ 2 * k C.s * p 0 + k C.t * p 2, p 2]
  have hU : (C.map j • (W⁄F)).toProjective = U⁄F := map_variableChange W C j
  have hκ : (C.map k • (W.map k)).toProjective = U.map k := map_variableChange W C k
  have hj (p : Fin 3 → R) : TF (j ∘ p) = j ∘ T p := by
    dsimp only [TF, T]
    rw [Projective.comp_fin3]
    simp only [map_add, map_mul, map_pow, Function.comp_apply]
  have hk (p : Fin 3 → R) : Tκ (k ∘ p) = k ∘ T p := by
    dsimp only [Tκ, T]
    rw [Projective.comp_fin3]
    simp only [map_add, map_mul, map_pow, Function.comp_apply]
  have hn (p : Fin 3 → R) : (W.map k).Nonsingular (k ∘ T p) ↔
      (U.map k).Nonsingular (k ∘ p) := by
    rw [← hk, ← hκ]
    exact projective_nonsingular_of_variableChange (W.map k).toProjective (C.map k) (k ∘ p)
  have hTF (p : Fin 3 → R) : (W⁄F).toProjective.Nonsingular (j ∘ T p) ↔
      (U⁄F).toProjective.Nonsingular (j ∘ p) := by
    rw [← hj, ← hU]
    exact projective_nonsingular_of_variableChange (W⁄F).toProjective (C.map j) (j ∘ p)
  have hsurj : Function.Surjective T := by
    intro p
    let x := (↑C.u⁻¹ : R) ^ 2 * (p 0 - C.r * p 2)
    let y := (↑C.u⁻¹ : R) ^ 3 * (p 1 - u ^ 2 * C.s * x - C.t * p 2)
    have hu : u * (↑C.u⁻¹ : R) = 1 := by exact_mod_cast C.u.mul_inv
    have hx : u ^ 2 * x = p 0 - C.r * p 2 := by
      unfold x
      rw [← mul_assoc, ← mul_pow, hu, one_pow, one_mul]
    have hy : u ^ 3 * y = p 1 - u ^ 2 * C.s * x - C.t * p 2 := by
      unfold y
      rw [← mul_assoc, ← mul_pow, hu, one_pow, one_mul]
    refine ⟨![x, y, p 2], ?_⟩
    rw [← Projective.fin3_def p]
    change ![u ^ 2 * x + C.r * p 2, u ^ 3 * y + u ^ 2 * C.s * x + C.t * p 2, p 2] =
      ![p 0, p 1, p 2]
    have hy' : p 1 - u ^ 2 * C.s * x - C.t * p 2 + u ^ 2 * C.s * x + C.t * p 2 =
        p 1 := by abel
    rw [hx, hy, sub_add_cancel, hy']
  have hex : ∃ g : (U⁄F).toProjective.Point ≃+ (W⁄F).toProjective.Point,
      ∀ p : (U⁄F).toProjective.Point, ∀ q : Fin 3 → F,
        p.point = ⟦q⟧ → (g p).point = ⟦TF q⟧ := by
    rw [← hU]
    exact projectivePoint_variableChange (W⁄F).toProjective (C.map j)
  obtain ⟨g, hg⟩ := hex
  unfold tamagawaNumber
  apply card_coset_range_eq g
  ext p
  constructor
  · rintro ⟨q, ⟨a, ha, hns⟩, rfl⟩
    refine ⟨T a, ?_, (hn a).mpr hns⟩
    rw [hg _ _ ha]
    exact congrArg Quotient.mk'' (hj a)
  · rintro ⟨a, ha, hns⟩
    obtain ⟨b, rfl⟩ := hsurj a
    obtain ⟨q, rfl⟩ := g.surjective p
    have hgood := (hn b).mp hns
    have hq : (U⁄F).toProjective.Nonsingular (j ∘ b) := by
      apply (hTF b).mp
      have hh := (g q).nonsingular
      rwa [ha] at hh
    let p₀ : (U⁄F).toProjective.Point :=
      ⟨(show (U⁄F).toProjective.NonsingularLift ⟦j ∘ b⟧ from hq)⟩
    have hqp : q = p₀ := g.injective (Projective.Point.ext (by
      rw [hg p₀ (j ∘ b) rfl, hj]
      exact ha))
    exact ⟨q, ⟨b, congrArg Projective.Point.point hqp, hgood⟩, rfl⟩

open Polynomial in
private lemma variableChange_integral_parameters {R F : Type*}
    [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (A B : WeierstrassCurve R) (r s t : F)
    (h₁ : 2 * s = algebraMap R F (B.a₁ - A.a₁))
    (h₂ : 3 * r = s ^ 2 + algebraMap R F A.a₁ * s + algebraMap R F (B.a₂ - A.a₂))
    (h₃ : 2 * t = algebraMap R F (B.a₃ - A.a₃) - algebraMap R F A.a₁ * r)
    (h₄ : algebraMap R F A.a₁ * t = 3 * r ^ 2 + 2 * algebraMap R F A.a₂ * r -
      algebraMap R F B.a₃ * s + algebraMap R F (A.a₄ - B.a₄))
    (h₆ : t ^ 2 = r ^ 3 + algebraMap R F A.a₂ * r ^ 2 + algebraMap R F A.a₄ * r -
      (algebraMap R F A.a₃ + algebraMap R F A.a₁ * r) * t + algebraMap R F (A.a₆ - B.a₆)) :
    (∃ x, algebraMap R F x = r) ∧ (∃ x, algebraMap R F x = s) ∧
      (∃ x, algebraMap R F x = t) := by
  let j := algebraMap R F
  have inv_unit (u : Rˣ) : j (↑u⁻¹ : R) * j (u : R) = 1 := by
    rw [← map_mul, show (↑u⁻¹ : R) * ↑u = 1 from u.inv_val, map_one]
  have hunit : IsUnit (2 : R) ∨ IsUnit (3 : R) := by
    have h := IsLocalRing.isUnit_or_isUnit_one_sub_self (- (2 : R))
    rw [show 1 - (-(2 : R)) = 3 by ring] at h
    exact h.imp (fun h₂ ↦ by simpa only [neg_neg] using h₂.neg) id
  have hrs : IsIntegral R r ∧ IsIntegral R s := by
    rcases hunit with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hunit₂ : j (↑u⁻¹ : R) * 2 = 1 := by
        have h := inv_unit u
        rw [hu] at h
        simpa only [j, map_ofNat] using h
      have hs : j ((↑u⁻¹ : R) * (B.a₁ - A.a₁)) = s := by
        rw [map_mul, ← h₁, ← mul_assoc, hunit₂, one_mul]
      let q : R[X] := C (↑u⁻¹ : R) * (C (B.a₃ - A.a₃) - C A.a₁ * X)
      have hq : q.eval₂ j r = t := by
        simp only [q, eval₂_mul, eval₂_sub, eval₂_C, eval₂_X]
        rw [← h₃, ← mul_assoc, hunit₂, one_mul]
      let p : R[X] := X ^ 3 + C A.a₂ * X ^ 2 + C A.a₄ * X -
        (C A.a₃ + C A.a₁ * X) * q + C (A.a₆ - B.a₆) - q ^ 2
      have hm : p.Monic := by dsimp only [p, q]; monicity!
      exact ⟨⟨p, hm, by
        change p.eval₂ j r = 0
        simp only [p, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, hq]
        linear_combination -h₆⟩, hs ▸ isIntegral_algebraMap⟩
    · have hunit₃ : j (↑u⁻¹ : R) * 3 = 1 := by
        have h := inv_unit u
        rw [hu] at h
        simpa only [j, map_ofNat] using h
      let g : R[X] := X ^ 2 + C A.a₁ * X + C (B.a₂ - A.a₂)
      have hg : g.eval₂ j s = 3 * r := by
        simp only [g, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
        exact h₂.symm
      let q : R[X] := C (↑u⁻¹ : R) * g
      have hq : q.eval₂ j s = r := by
        simp only [q, eval₂_mul, eval₂_C, hg]
        rw [← mul_assoc, hunit₃, one_mul]
      let p : R[X] := g ^ 2 + C A.a₂ * C 2 * g - C 3 * C B.a₃ * X + C 3 * C (A.a₄ - B.a₄)
      have hp : p.eval₂ j s = 3 * j A.a₁ * t := by
        simp only [p, eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, hg]
        simp only [j, map_ofNat]
        linear_combination -3 * h₄
      let P : R[X] := p ^ 2 - (C 9 * C A.a₁ ^ 2 *
        (q ^ 3 + C A.a₂ * q ^ 2 + C A.a₄ * q + C (A.a₆ - B.a₆)) -
        C 3 * C A.a₁ * (C A.a₃ + C A.a₁ * q) * p)
      have hm : P.Monic := by dsimp only [P, p, q, g]; monicity!
      have hs : IsIntegral R s := ⟨P, hm, by
        change P.eval₂ j s = 0
        simp only [P, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, hq, hp]
        simp only [j, map_ofNat]
        linear_combination 9 * (algebraMap R F A.a₁) ^ 2 * h₆⟩
      have hr : IsIntegral R r := by
        obtain ⟨s₀, hs₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
        have H : j (↑u⁻¹ * (s₀ ^ 2 + A.a₁ * s₀ + (B.a₂ - A.a₂))) = r := by
          rw [← hq]
          simp only [q, g, eval₂_mul, eval₂_C, eval₂_add, eval₂_pow, eval₂_X, map_mul, map_add,
            map_pow, j, hs₀]
        exact H ▸ isIntegral_algebraMap
      exact ⟨hr, hs⟩
  obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrs.1
  have ht : IsIntegral R t := by
    let p : R[X] := X ^ 2 + (C A.a₃ + C A.a₁ * C r₀) * X -
      (C r₀ ^ 3 + C A.a₂ * C r₀ ^ 2 + C A.a₄ * C r₀ + C (A.a₆ - B.a₆))
    refine ⟨p, by dsimp only [p]; monicity!, ?_⟩
    simp only [p, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, hr₀]
    linear_combination h₆
  exact ⟨⟨r₀, hr₀⟩, IsIntegrallyClosed.isIntegral_iff.mp hrs.2,
    IsIntegrallyClosed.isIntegral_iff.mp ht⟩

private lemma integralModels_variableChange_of_discr_val_eq {R F : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F]
    [Algebra R F] [IsFractionRing R F] (A B : WeierstrassCurve R) (C : VariableChange F)
    (hC : C • (A⁄F) = B⁄F) (hΔ : (A⁄F).Δ ≠ 0)
    (hval : (IsDiscreteValuationRing.maximalIdeal R).valuation F (A⁄F).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation F (B⁄F).Δ) :
    ∃ D : VariableChange R, D • A = B := by
  let v := IsDiscreteValuationRing.maximalIdeal R
  let j := algebraMap R F
  have hv : v.valuation F (C.u : F) = 1 := by
    rw [← hC, variableChange_Δ, map_mul, map_pow] at hval
    have Hcancel : 1 * v.valuation F (A⁄F).Δ =
        v.valuation F (↑C.u⁻¹ : F) ^ 12 * v.valuation F (A⁄F).Δ := by
      simpa only [one_mul] using hval
    have H := mul_right_cancel₀ ((v.valuation F).ne_zero_iff.mpr hΔ) Hcancel
    have H' := (pow_eq_one_iff_of_nonneg (zero_le (a := v.valuation F (↑C.u⁻¹ : F)))
      (by decide : (12 : ℕ) ≠ 0)).mp H.symm
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at H'
    exact H'
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : R, j u₀ = C.u := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one F (C.u : F)
    intro w
    have hw : w = v := by
      apply HeightOneSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal (w.isPrime.isMaximal w.ne_bot)
    rw [hw, hv]
  have hu' : IsUnit u₀ := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    apply (v.valuation_eq_one_iff_notMem (K := F)).mp
    change v.valuation F (j u₀) = 1
    rw [hu₀, hv]
  let u := hu'.unit
  have hu : j (↑u : R) = C.u := hu'.unit_spec ▸ hu₀
  let T : VariableChange F := ⟨1, C.r, C.s, C.t⟩
  let B' : WeierstrassCurve R := ⟨(u : R) * B.a₁, (u : R)^2 * B.a₂,
    (u : R)^3 * B.a₃, (u : R)^4 * B.a₄, (u : R)^6 * B.a₆⟩
  have hscale (n : ℕ) (x y : F) (h : (↑C.u⁻¹ : F)^n * x = y) :
      (C.u : F)^n * y = x := by
    rw [← h, ← mul_assoc, ← mul_pow, show (C.u : F) * ↑C.u⁻¹ = 1 from C.u.val_inv,
      one_pow, one_mul]
  have H₁ := congrArg WeierstrassCurve.a₁ hC
  have H₂ := congrArg WeierstrassCurve.a₂ hC
  have H₃ := congrArg WeierstrassCurve.a₃ hC
  have H₄ := congrArg WeierstrassCurve.a₄ hC
  have H₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_def, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    at H₁ H₂ H₃ H₄ H₆
  have K₁ := hscale 1 _ _ (by simpa only [pow_one] using H₁)
  have K₂ := hscale 2 _ _ H₂
  have K₃ := hscale 3 _ _ H₃
  have K₄ := hscale 4 _ _ H₄
  have K₆ := hscale 6 _ _ H₆
  simp only [pow_one] at K₁
  have hT : T • (A⁄F) = B'⁄F := by
    ext1
    all_goals
      simp only [T, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
        WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, B', map_mul, map_pow]
      rw [show algebraMap R F (u : R) = C.u from hu]
      first | exact K₁.symm | exact K₂.symm | exact K₃.symm | exact K₄.symm | exact K₆.symm
  have h₁ := congrArg WeierstrassCurve.a₁ hT
  have h₂ := congrArg WeierstrassCurve.a₂ hT
  have h₃ := congrArg WeierstrassCurve.a₃ hT
  have h₄ := congrArg WeierstrassCurve.a₄ hT
  have h₆ := congrArg WeierstrassCurve.a₆ hT
  simp only [T, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
    WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h₁ h₂ h₃ h₄ h₆
  obtain ⟨⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩ :=
    variableChange_integral_parameters A B' C.r C.s C.t
      (by rw [map_sub]; linear_combination h₁)
      (by rw [map_sub]; linear_combination h₂)
      (by rw [map_sub]; linear_combination h₃)
      (by rw [map_sub]; linear_combination -h₄ - C.s * h₃)
      (by rw [map_sub]; linear_combination -h₆)
  let D : VariableChange R := ⟨u, r₀, s₀, t₀⟩
  have hDC : D.map j = C := by
    ext
    · exact hu
    · exact hr₀
    · exact hs₀
    · exact ht₀
  refine ⟨D, ?_⟩
  have h := (map_variableChange A D j).symm.trans (hDC.symm ▸ hC)
  ext1
  all_goals
    apply IsFractionRing.injective R F
    first
    | exact congrArg WeierstrassCurve.a₁ h
    | exact congrArg WeierstrassCurve.a₂ h
    | exact congrArg WeierstrassCurve.a₃ h
    | exact congrArg WeierstrassCurve.a₄ h
    | exact congrArg WeierstrassCurve.a₆ h

private lemma tamagawaProduct_map_eq {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃+* L) (E : Affine F) [E.IsElliptic] :
    tamagawaProduct (E.map e.toRingHom).toProjective = tamagawaProduct E.toProjective := by
  let f : F ≃ₐ[ℚ] L := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ by simp)
  let eR : 𝓞 F ≃+* 𝓞 L := (f.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  let w := HeightOneSpectrum.equivOfRingEquiv eR
  unfold tamagawaProduct
  rw [← finprod_comp_equiv w]
  apply congrArg finprod
  funext p
  let R := p.adicCompletionIntegers F
  let S := (w p).adicCompletionIntegers L
  let V := p.adicCompletion F
  let U := (w p).adicCompletion L
  obtain ⟨eV, eI, hV, hI⟩ := adicCompletion_transport e eR (fun _ ↦ rfl) p
  let W := E⁄V
  let Z := (E.map e.toRingHom)⁄U
  have hWZ : W.map eV.toRingHom = Z := by
    simp only [W, Z, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg E.map (RingHom.ext hV)
  let A := (W.minimal R).integralModel R
  let B := (Z.minimal S).integralModel S
  let A' := A.map eI.toRingHom
  have hA : A⁄V = W.minimal R := baseChange_integralModel_eq R _
  have hB : B⁄U = Z.minimal S := baseChange_integralModel_eq S _
  have hA' : A'⁄U = (W.minimal R).map eV.toRingHom := by
    rw [← hA]
    simp only [A', WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg A.map (RingHom.ext hI).symm
  let C := (W.exists_isMinimal R).choose
  let D := (Z.exists_isMinimal S).choose
  have hC : A'⁄U = C.map eV.toRingHom • Z := by
    rw [hA', ← hWZ, map_variableChange]
    rfl
  have hD : B⁄U = D • Z := hB
  have hrel : (D * (C.map eV.toRingHom)⁻¹) • (A'⁄U) = B⁄U := by
    rw [hC, hD, ← mul_smul]
    simp [mul_assoc]
  have hΔ : (A'⁄U).Δ ≠ 0 := by
    rw [hC, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (C.map eV.toRingHom).u⁻¹.ne_zero) (by
      simp only [Z, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
        map_ne_zero_iff _ (RingHom.injective _)]
      exact E.coe_Δ' ▸ E.Δ'.ne_zero)
  have heq : (IsDiscreteValuationRing.maximalIdeal S).valuation U (A'⁄U).Δ =
      (IsDiscreteValuationRing.maximalIdeal S).valuation U (B⁄U).Δ := by
    rw [hA', hB, WeierstrassCurve.map_Δ]
    have hm : HeightOneSpectrum.equivOfRingEquiv eI (IsDiscreteValuationRing.maximalIdeal R) =
        IsDiscreteValuationRing.maximalIdeal S := by
      apply HeightOneSpectrum.ext
      rw [heightOne_asIdeal_map]
      exact IsLocalRing.map_ringEquiv_maximalIdeal eI
    have hv := adicValuation_eq_of_ringEquiv eI eV hI (IsDiscreteValuationRing.maximalIdeal R)
      (W.minimal R).Δ
    rw [hm] at hv
    have h := minimal_discr_val_eq_of_ringEquiv eI eV hI W
    rw [hWZ] at h
    exact hv.trans h.symm
  obtain ⟨D', hD'⟩ := integralModels_variableChange_of_discr_val_eq A' B _ hrel hΔ heq
  change tamagawaNumber (V := U) B.toProjective = tamagawaNumber (V := V) A.toProjective
  rw [← hD']
  exact (tamagawaNumber_variableChange_eq A'.toProjective D').trans
    (tamagawaNumber_map_eq eI eV hI A.toProjective)

open scoped Topology in
private lemma krull_continuous_of_conjugation {F L : Type*} [Field F] [Field L]
    (e : AlgebraicClosure F ≃+* AlgebraicClosure L)
    (g : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L))
    (hg : ∀ (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) x, g σ (e x) = e (σ x)) :
    Continuous g := by
  classical
  apply continuous_of_tendsto_nhds_one g
  intro s hs
  obtain ⟨B, hB, hBs⟩ := (krullTopology_mem_nhds_one_iff L (AlgebraicClosure L) s).mp hs
  let _ := hB
  let b := Module.finBasis L B
  let t := Set.range fun i ↦ e.symm (b i : AlgebraicClosure L)
  let A := IntermediateField.adjoin F t
  have hA : FiniteDimensional F A :=
    IntermediateField.finiteDimensional_adjoin (S := t) fun a _ ↦ Algebra.IsIntegral.isIntegral a
  apply (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) _).mpr
  refine ⟨A, hA, fun σ hσ ↦ hBs ?_⟩
  apply (IntermediateField.mem_fixingSubgroup_iff B (g σ)).mpr
  have hσi (i : Fin (Module.finrank L B)) : g σ (b i : AlgebraicClosure L) = b i := by
    have H := (IntermediateField.mem_fixingSubgroup_iff A σ).mp hσ
      (e.symm (b i : AlgebraicClosure L)) (IntermediateField.subset_adjoin F t ⟨i, rfl⟩)
    simpa only [e.apply_symm_apply, H] using hg σ (e.symm (b i : AlgebraicClosure L))
  have hl : (g σ).toLinearMap.comp B.val.toLinearMap = B.val.toLinearMap := by
    apply b.ext
    intro i
    exact hσi i
  intro x hx
  exact LinearMap.congr_fun hl (⟨x, hx⟩ : B)

private lemma absoluteGalois_transport {F L : Type*} [Field F] [Field L] (e : F ≃+* L) :
    ∃ (d : AlgebraicClosure F ≃+* AlgebraicClosure L)
      (g : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ≃* (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)),
      (∀ a, d (algebraMap F (AlgebraicClosure F) a) =
        algebraMap L (AlgebraicClosure L) (e a)) ∧
      (∀ (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) x, g σ (d x) = d (σ x)) ∧
      Continuous g ∧ Continuous g.symm := by
  let d := IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure L) e
  have hd := IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure F) (AlgebraicClosure L) e
  have hd' := IsAlgClosure.equivOfEquiv_symm_algebraMap (AlgebraicClosure F) (AlgebraicClosure L) e
  let f (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) :=
    AlgEquiv.ofRingEquiv (f := d.symm.trans (σ.toRingEquiv.trans d)) fun a ↦ by
      change d (σ (d.symm (algebraMap L (AlgebraicClosure L) a))) = _
      rw [hd', AlgEquiv.commutes, hd, e.apply_symm_apply]
  let f' (σ : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    AlgEquiv.ofRingEquiv (f := d.trans (σ.toRingEquiv.trans d.symm)) fun a ↦ by
      change d.symm (σ (d (algebraMap F (AlgebraicClosure F) a))) = _
      rw [hd, AlgEquiv.commutes, hd', e.symm_apply_apply]
  let g : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ≃* (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) :=
    { toFun := f
      invFun := f'
      left_inv := fun σ ↦ AlgEquiv.ext fun a ↦ by
        change d.symm (d (σ (d.symm (d a)))) = σ a
        simp
      right_inv := fun σ ↦ AlgEquiv.ext fun a ↦ by
        change d (d.symm (σ (d (d.symm a)))) = σ a
        simp
      map_mul' := fun σ τ ↦ AlgEquiv.ext fun a ↦ by
        change d (σ (τ (d.symm a))) = d (σ (d.symm (d (τ (d.symm a)))))
        rw [d.symm_apply_apply] }
  have hg (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (x : AlgebraicClosure F) : g σ (d x) = d (σ x) := by
    change d (σ (d.symm (d x))) = _
    rw [d.symm_apply_apply]
  have hg' (σ : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)) (x : AlgebraicClosure L) :
      g.symm σ (d.symm x) = d.symm (σ x) := by
    change d.symm (σ (d (d.symm x))) = _
    rw [d.apply_symm_apply]
  exact ⟨d, g, hd, hg, krull_continuous_of_conjugation d g.toMonoidHom hg,
    krull_continuous_of_conjugation d.symm g.symm.toMonoidHom hg'⟩

private lemma exists_point_addEquiv_of_ringEquiv
    {F₁ : Type*} {F₂ : Type*} [Field F₁] [Field F₂]
    (g : F₁ ≃+* F₂) {W₁ : Affine F₁} {W₂ : Affine F₂} (hW : W₁.map g.toRingHom = W₂) :
    ∃ ψ : W₁.Point ≃+ W₂.Point,
      (ψ 0 = 0) ∧
      (∀ (x y : F₁) (h : W₁.Nonsingular x y),
        ∃ h' : W₂.Nonsingular (g x) (g y), ψ (.some x y h) = .some (g x) (g y) h') := by
  subst hW
  let : Algebra F₁ F₂ := RingHom.toAlgebra g.toRingHom
  let f : F₁ →ₐ[F₁] F₂ := Algebra.ofId F₁ F₂
  let fInv : F₂ →ₐ[F₁] F₁ :=
    { toRingHom := g.symm.toRingHom
      commutes' := fun r ↦ g.symm_apply_apply r }
  have hbc : (W₁⁄F₁).toAffine = W₁ := WeierstrassCurve.map_id W₁
  let e1 : W₁.Point ≃+ Affine.Point (W₁⁄F₁) :=
    { toFun := fun P ↦ match P with
        | 0 => 0
        | .some x y h => .some x y (by simpa [hbc] using h)
      invFun := fun P ↦ match P with
        | 0 => 0
        | .some x y h => .some x y (by simpa [hbc] using h)
      left_inv := fun P ↦ by cases P <;> rfl
      right_inv := fun P ↦ by cases P <;> rfl
      map_add' := fun P Q ↦ by
        rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
        · rfl
        · rfl
        · rfl
        · by_cases hxy : x₁ = x₂ ∧ y₁ = W₁.negY x₂ y₂
          · have hxy' : x₁ = x₂ ∧ y₁ = (W₁⁄F₁).toAffine.negY x₂ y₂ := by simpa [hbc] using hxy
            simp [Affine.Point.add_of_Y_eq hxy.1 hxy.2, Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
          · have hxy' : ¬(x₁ = x₂ ∧ y₁ = (W₁⁄F₁).toAffine.negY x₂ y₂) := by simpa [hbc] using hxy
            simp only [Affine.Point.add_some hxy, Affine.Point.add_some hxy',
              Affine.Point.some.injEq]
            constructor <;> simp [hbc] }
  let fwd : W₁.Point →+ Affine.Point (W₁⁄F₂) := (Affine.Point.map (W' := W₁) f).comp e1.toAddMonoidHom
  let bwd : Affine.Point (W₁⁄F₂) →+ W₁.Point := e1.symm.toAddMonoidHom.comp (Affine.Point.map (W' := W₁) fInv)
  have hleft : Function.LeftInverse bwd fwd := by
    intro P
    cases P with
    | zero => rfl
    | some x y h =>
      change e1.symm (Affine.Point.map (W' := W₁) fInv (Affine.Point.map (W' := W₁) f (.some x y (by simpa [hbc] using h)))) = _
      simp [Affine.Point.map_some, f, fInv, e1, Algebra.ofId_apply]
  have hright : Function.RightInverse bwd fwd := by
    intro P
    cases P with
    | zero => rfl
    | some x y h =>
      change Affine.Point.map (W' := W₁) f (e1 (e1.symm (Affine.Point.map (W' := W₁) fInv (.some x y h)))) = _
      rw [e1.apply_symm_apply]
      simp only [Affine.Point.map_some, Affine.Point.some.injEq]
      exact ⟨g.apply_symm_apply x, g.apply_symm_apply y⟩
  refine ⟨AddEquiv.mk ⟨fwd, bwd, hleft, hright⟩ fwd.map_add, rfl, ?_⟩
  intro x y h
  exact ⟨_, rfl⟩

private lemma exists_infinitePlace_completion_ringEquiv
    {K₁ : Type*} {K₂ : Type*} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    (e : K₁ ≃+* K₂) (v₂ : InfinitePlace K₂) :
    ∃ (v₁ : InfinitePlace K₁) (eV : v₁.Completion ≃+* v₂.Completion),
      ∀ x : K₁, eV (algebraMap K₁ v₁.Completion x) = algebraMap K₂ v₂.Completion (e x) := by
  obtain ⟨vEquiv, hv, _, _⟩ := infinitePlace_transport e
  let v₁ : InfinitePlace K₁ := vEquiv.symm v₂
  have hv_eq : ∀ x : K₁, v₁.1 x = v₂.1 (e x) := by
    intro x
    change v₁ x = v₂ (e x)
    simpa [v₁] using (hv v₁ x).symm
  let f : WithAbs v₁.1 ≃+* WithAbs v₂.1 :=
    (WithAbs.equiv v₁.1).trans (e.trans (WithAbs.equiv v₂.1).symm)
  have hf_isom : Isometry f := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    change v₂.1 (e (WithAbs.equiv v₁.1 (x - y))) = v₁.1 (WithAbs.equiv v₁.1 (x - y))
    exact (hv_eq _).symm
  have hf_inv_isom : Isometry f.symm := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    have := hf_isom.dist_eq (f.symm x) (f.symm y)
    simpa using this.symm
  let cEquiv : v₁.1.Completion ≃+* v₂.1.Completion :=
    UniformSpace.Completion.mapRingEquiv f hf_isom.continuous hf_inv_isom.continuous
  let eV : v₁.Completion ≃+* v₂.Completion :=
    ((InfinitePlace.Completion.equiv v₁).trans cEquiv).trans
      (InfinitePlace.Completion.equiv v₂).symm
  refine ⟨v₁, eV, ?_⟩
  intro x
  apply InfinitePlace.Completion.ext
  change InfinitePlace.Completion.equiv v₂ (eV (algebraMap K₁ v₁.Completion x)) =
    InfinitePlace.Completion.equiv v₂ (algebraMap K₂ v₂.Completion (e x))
  simp only [eV, RingEquiv.coe_trans, Function.comp_apply, RingEquiv.apply_symm_apply]
  have hcoe := UniformSpace.Completion.mapRingHom_coe (f := f.toRingHom) hf_isom.continuous
    ((WithAbs.equiv v₁.1).symm x)
  change UniformSpace.Completion.mapRingHom f.toRingHom hf_isom.continuous
    ((WithAbs.equiv v₁.1).symm x : v₁.1.Completion) =
    ((WithAbs.equiv v₂.1).symm (e x) : v₂.1.Completion)
  simpa [f] using hcoe

private lemma sha_equiv_of_ringEquiv
    {K₁ : Type*} {K₂ : Type*} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    (e : K₁ ≃+* K₂) (E : Affine K₁) :
    Nonempty (sha E ≃ sha (E.map e.toRingHom)) := by
  obtain ⟨eBar, φ₀, heBar, hφ_eq₀, hφ_cont₀, hφ_inv_cont₀⟩ := absoluteGalois_transport e
  let φ : Field.absoluteGaloisGroup K₁ ≃* Field.absoluteGaloisGroup K₂ := φ₀
  have hφ_eq : ∀ (σ : Field.absoluteGaloisGroup K₁) (x : AlgebraicClosure K₁),
      (φ σ).toAlgHom (eBar x) = eBar (σ.toAlgHom x) := hφ_eq₀
  have hφ_cont : Continuous φ := hφ_cont₀
  have hφ_inv_cont : Continuous φ.symm := hφ_inv_cont₀
  have heBar_symm : ∀ y : K₂, eBar.symm (algebraMap K₂ (AlgebraicClosure K₂) y) =
      algebraMap K₁ (AlgebraicClosure K₁) (e.symm y) := by
    intro y; apply eBar.injective; simp [heBar]
  have hφ_symm_eq : ∀ (τ : Field.absoluteGaloisGroup K₂) (y : AlgebraicClosure K₂),
      (φ.symm τ).toAlgHom (eBar.symm y) = eBar.symm (τ.toAlgHom y) := by
    intro τ y
    apply eBar.injective
    have := hφ_eq (φ.symm τ) (eBar.symm y)
    simpa [φ.apply_symm_apply] using this.symm
  let E₂ : Affine K₂ := E.map e.toRingHom
  have hE_eq : (E⁄(AlgebraicClosure K₁)).toAffine.map eBar.toRingHom =
      (E₂⁄(AlgebraicClosure K₂)).toAffine := by
    apply congrArg WeierstrassCurve.toAffine
    change WeierstrassCurve.map (WeierstrassCurve.map E (algebraMap K₁ (AlgebraicClosure K₁))) eBar.toRingHom =
      WeierstrassCurve.map (WeierstrassCurve.map E e.toRingHom) (algebraMap K₂ (AlgebraicClosure K₂))
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1
    ext x
    exact heBar x
  obtain ⟨ψ, hψ0, hψ_some⟩ := exists_point_addEquiv_of_ringEquiv eBar hE_eq
  have hψ_gal : ∀ (σ : Field.absoluteGaloisGroup K₁) (P : Affine.Point (E⁄(AlgebraicClosure K₁))),
      ψ (Affine.Point.map (W' := E) σ.toAlgHom P) =
        Affine.Point.map (W' := E₂) (φ σ).toAlgHom (ψ P) := by
    intro σ P
    cases P with
    | zero =>
      change ψ (Affine.Point.map (W' := E) σ.toAlgHom 0) =
        Affine.Point.map (W' := E₂) (φ σ).toAlgHom (ψ 0)
      rw [Affine.Point.map_zero, hψ0, Affine.Point.map_zero]
    | some x y h =>
      obtain ⟨h', hψP⟩ := hψ_some x y h
      rw [hψP, Affine.Point.map_some, Affine.Point.map_some]
      obtain ⟨h'', hψσP⟩ := hψ_some (σ.toAlgHom x) (σ.toAlgHom y) _
      rw [hψσP, Affine.Point.some.injEq]
      exact ⟨(hφ_eq σ x).symm, (hφ_eq σ y).symm⟩
  have hψ_symm_gal : ∀ (τ : Field.absoluteGaloisGroup K₂)
      (P : Affine.Point (E₂⁄(AlgebraicClosure K₂))),
      ψ.symm (Affine.Point.map (W' := E₂) τ.toAlgHom P) =
        Affine.Point.map (W' := E) (φ.symm τ).toAlgHom (ψ.symm P) := by
    intro τ P
    apply ψ.injective
    rw [ψ.apply_symm_apply, hψ_gal, φ.apply_symm_apply, ψ.apply_symm_apply]
  have hloc_fwd : ∀ (V₁ : Type _) [Field V₁] [Algebra K₁ V₁]
      (V₂ : Type _) [Field V₂] [Algebra K₂ V₂]
      (eV : V₁ ≃+* V₂)
      (_ : ∀ x : K₁, eV (algebraMap K₁ V₁ x) = algebraMap K₂ V₂ (e x))
      (c : Field.absoluteGaloisGroup K₁ → Affine.Point (E⁄(AlgebraicClosure K₁))),
      locallyTrivial E c V₁ →
        locallyTrivial E₂ (fun τ ↦ ψ (c (φ.symm τ))) V₂ := by
    intro V₁ _ _ V₂ _ _ eV heV c hc j₂
    obtain ⟨eVBar, φV₀, heVBar, hφV_eq₀, _, _⟩ := absoluteGalois_transport eV
    let φV : Field.absoluteGaloisGroup V₁ ≃* Field.absoluteGaloisGroup V₂ := φV₀
    have hφV_eq : ∀ (τ : Field.absoluteGaloisGroup V₁) (x : AlgebraicClosure V₁),
        (φV τ).toAlgHom (eVBar x) = eVBar (τ.toAlgHom x) := hφV_eq₀
    have heVBar_symm : ∀ y : V₂, eVBar.symm (algebraMap V₂ (AlgebraicClosure V₂) y) =
        algebraMap V₁ (AlgebraicClosure V₁) (eV.symm y) := by
      intro y; apply eVBar.injective; simp [heVBar]
    have hEV_eq : (E⁄(AlgebraicClosure V₁)).toAffine.map eVBar.toRingHom =
        (E₂⁄(AlgebraicClosure V₂)).toAffine := by
      apply congrArg WeierstrassCurve.toAffine
      change WeierstrassCurve.map (WeierstrassCurve.map E (algebraMap K₁ (AlgebraicClosure V₁))) eVBar.toRingHom =
        WeierstrassCurve.map (WeierstrassCurve.map E e.toRingHom) (algebraMap K₂ (AlgebraicClosure V₂))
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply K₁ V₁ (AlgebraicClosure V₁),
        IsScalarTower.algebraMap_apply K₂ V₂ (AlgebraicClosure V₂)]
      exact (heVBar _).trans (congrArg _ (heV x))
    obtain ⟨ψV, hψV0, hψV_some⟩ := exists_point_addEquiv_of_ringEquiv eVBar hEV_eq
    let j₁ : AlgebraicClosure K₁ →ₐ[K₁] AlgebraicClosure V₁ :=
      { toRingHom := (eVBar.symm.toRingHom.comp j₂.toRingHom).comp eBar.toRingHom
        commutes' := fun x ↦ by
          change eVBar.symm (j₂ (eBar (algebraMap K₁ (AlgebraicClosure K₁) x))) = _
          rw [heBar, j₂.commutes, IsScalarTower.algebraMap_apply K₂ V₂ (AlgebraicClosure V₂),
            ← heV, heVBar_symm, eV.symm_apply_apply,
            ← IsScalarTower.algebraMap_apply K₁ V₁ (AlgebraicClosure V₁)] }
    obtain ⟨P₁, hP₁⟩ := hc j₁
    refine ⟨ψV P₁, fun τ₂ σ₂ hcompat₂ ↦ ?_⟩
    let τ₁ : Field.absoluteGaloisGroup V₁ := φV.symm τ₂
    have hφV_symm : ∀ z : AlgebraicClosure V₂, τ₁.toAlgHom (eVBar.symm z) = eVBar.symm (τ₂.toAlgHom z) := by
      intro z; apply eVBar.injective
      have := hφV_eq (φV.symm τ₂) (eVBar.symm z)
      simpa [τ₁, φV.apply_symm_apply] using this.symm
    have hcompat₁ : ∀ x : AlgebraicClosure K₁, τ₁.toAlgHom (j₁ x) = j₁ ((φ.symm σ₂).toAlgHom x) := by
      intro x
      change τ₁.toAlgHom (eVBar.symm (j₂ (eBar x))) = eVBar.symm (j₂ (eBar ((φ.symm σ₂).toAlgHom x)))
      have hσ : eBar ((φ.symm σ₂).toAlgHom x) = σ₂.toAlgHom (eBar x) := by
        have := hφ_eq (φ.symm σ₂) x
        simpa [φ.apply_symm_apply] using this.symm
      rw [hφV_symm, hσ, hcompat₂ (eBar x)]
    have heq₁ := hP₁ τ₁ (φ.symm σ₂) hcompat₁
    have hcomm_j : ∀ Q : Affine.Point (E⁄(AlgebraicClosure K₁)),
        ψV (Affine.Point.map (W' := E) j₁ Q) =
          Affine.Point.map (W' := E₂) j₂ (ψ Q) := by
      intro Q
      cases Q with
      | zero =>
        change ψV (Affine.Point.map (W' := E) j₁ 0) = Affine.Point.map (W' := E₂) j₂ (ψ 0)
        rw [Affine.Point.map_zero, hψV0, hψ0, Affine.Point.map_zero]
      | some x y h =>
        obtain ⟨h₁, hψQ⟩ := hψ_some x y h
        rw [hψQ, Affine.Point.map_some, Affine.Point.map_some]
        obtain ⟨h₂, hψVQ⟩ := hψV_some (j₁ x) (j₁ y) _
        rw [hψVQ, Affine.Point.some.injEq]
        exact ⟨eVBar.apply_symm_apply _, eVBar.apply_symm_apply _⟩
    have hcomm_τ : ∀ Q : Affine.Point (E⁄(AlgebraicClosure V₁)),
        ψV (Affine.Point.map (W' := E) (τ₁.restrictScalars K₁).toAlgHom Q) =
          Affine.Point.map (W' := E₂) (τ₂.restrictScalars K₂).toAlgHom (ψV Q) := by
      intro Q
      cases Q with
      | zero =>
        change ψV (Affine.Point.map (W' := E) (τ₁.restrictScalars K₁).toAlgHom 0) =
          Affine.Point.map (W' := E₂) (τ₂.restrictScalars K₂).toAlgHom (ψV 0)
        rw [Affine.Point.map_zero, hψV0, Affine.Point.map_zero]
      | some x y h =>
        obtain ⟨h₁, hψVQ⟩ := hψV_some x y h
        rw [hψVQ, Affine.Point.map_some, Affine.Point.map_some]
        obtain ⟨h₂, hψVτQ⟩ := hψV_some ((τ₁.restrictScalars K₁).toAlgHom x)
          ((τ₁.restrictScalars K₁).toAlgHom y) _
        rw [hψVτQ, Affine.Point.some.injEq]
        have hx : eVBar (τ₁.toAlgHom x) = τ₂.toAlgHom (eVBar x) := by
          simpa [τ₁, φV.apply_symm_apply] using (hφV_eq (φV.symm τ₂) x).symm
        have hy : eVBar (τ₁.toAlgHom y) = τ₂.toAlgHom (eVBar y) := by
          simpa [τ₁, φV.apply_symm_apply] using (hφV_eq (φV.symm τ₂) y).symm
        exact ⟨hx, hy⟩
    calc
      Affine.Point.map (W' := E₂) j₂ (ψ (c (φ.symm σ₂)))
          = ψV (Affine.Point.map (W' := E) j₁ (c (φ.symm σ₂))) := (hcomm_j _).symm
      _ = ψV (Affine.Point.map (W' := E) (τ₁.restrictScalars K₁).toAlgHom P₁ - P₁) := by rw [heq₁]
      _ = ψV (Affine.Point.map (W' := E) (τ₁.restrictScalars K₁).toAlgHom P₁) - ψV P₁ := map_sub ψV _ _
      _ = Affine.Point.map (W' := E₂) (τ₂.restrictScalars K₂).toAlgHom (ψV P₁) - ψV P₁ := by
          rw [hcomm_τ]
  have hloc_bwd : ∀ (V₁ : Type _) [Field V₁] [Algebra K₁ V₁]
      (V₂ : Type _) [Field V₂] [Algebra K₂ V₂]
      (eV : V₁ ≃+* V₂)
      (_ : ∀ x : K₁, eV (algebraMap K₁ V₁ x) = algebraMap K₂ V₂ (e x))
      (c : Field.absoluteGaloisGroup K₂ → Affine.Point (E₂⁄(AlgebraicClosure K₂))),
      locallyTrivial E₂ c V₂ →
        locallyTrivial E (fun σ ↦ ψ.symm (c (φ σ))) V₁ := by
    intro V₁ _ _ V₂ _ _ eV heV c hc j₁
    obtain ⟨eVBar, φV₀, heVBar, hφV_eq₀, _, _⟩ := absoluteGalois_transport eV
    let φV : Field.absoluteGaloisGroup V₁ ≃* Field.absoluteGaloisGroup V₂ := φV₀
    have hφV_eq : ∀ (τ : Field.absoluteGaloisGroup V₁) (x : AlgebraicClosure V₁),
        (φV τ).toAlgHom (eVBar x) = eVBar (τ.toAlgHom x) := hφV_eq₀
    have hEV_eq : (E⁄(AlgebraicClosure V₁)).toAffine.map eVBar.toRingHom =
        (E₂⁄(AlgebraicClosure V₂)).toAffine := by
      apply congrArg WeierstrassCurve.toAffine
      change WeierstrassCurve.map (WeierstrassCurve.map E (algebraMap K₁ (AlgebraicClosure V₁))) eVBar.toRingHom =
        WeierstrassCurve.map (WeierstrassCurve.map E e.toRingHom) (algebraMap K₂ (AlgebraicClosure V₂))
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply K₁ V₁ (AlgebraicClosure V₁),
        IsScalarTower.algebraMap_apply K₂ V₂ (AlgebraicClosure V₂)]
      exact (heVBar _).trans (congrArg _ (heV x))
    obtain ⟨ψV, hψV0, hψV_some⟩ := exists_point_addEquiv_of_ringEquiv eVBar hEV_eq
    let j₂ : AlgebraicClosure K₂ →ₐ[K₂] AlgebraicClosure V₂ :=
      { toRingHom := (eVBar.toRingHom.comp j₁.toRingHom).comp eBar.symm.toRingHom
        commutes' := fun y ↦ by
          change eVBar (j₁ (eBar.symm (algebraMap K₂ (AlgebraicClosure K₂) y))) = _
          rw [heBar_symm, j₁.commutes, IsScalarTower.algebraMap_apply K₁ V₁ (AlgebraicClosure V₁),
            heVBar, heV, e.apply_symm_apply,
            ← IsScalarTower.algebraMap_apply K₂ V₂ (AlgebraicClosure V₂)] }
    obtain ⟨P₂, hP₂⟩ := hc j₂
    refine ⟨ψV.symm P₂, fun τ₁ σ₁ hcompat₁ ↦ ?_⟩
    let τ₂ : Field.absoluteGaloisGroup V₂ := φV τ₁
    have hcompat₂ : ∀ y : AlgebraicClosure K₂, τ₂.toAlgHom (j₂ y) = j₂ ((φ σ₁).toAlgHom y) := by
      intro y
      change (φV τ₁).toAlgHom (eVBar (j₁ (eBar.symm y))) = eVBar (j₁ (eBar.symm ((φ σ₁).toAlgHom y)))
      have hσ : eBar.symm ((φ σ₁).toAlgHom y) = σ₁.toAlgHom (eBar.symm y) := by
        have := hφ_symm_eq (φ σ₁) y
        simpa [φ.symm_apply_apply] using this.symm
      rw [hφV_eq, hσ, hcompat₁ (eBar.symm y)]
    have heq₂ := hP₂ τ₂ (φ σ₁) hcompat₂
    have hcomm_j : ∀ Q : Affine.Point (E⁄(AlgebraicClosure K₁)),
        ψV (Affine.Point.map (W' := E) j₁ Q) =
          Affine.Point.map (W' := E₂) j₂ (ψ Q) := by
      intro Q
      cases Q with
      | zero =>
        change ψV (Affine.Point.map (W' := E) j₁ 0) = Affine.Point.map (W' := E₂) j₂ (ψ 0)
        rw [Affine.Point.map_zero, hψV0, hψ0, Affine.Point.map_zero]
      | some x y h =>
        obtain ⟨h₁, hψQ⟩ := hψ_some x y h
        rw [hψQ, Affine.Point.map_some, Affine.Point.map_some]
        obtain ⟨h₂, hψVQ⟩ := hψV_some (j₁ x) (j₁ y) _
        rw [hψVQ, Affine.Point.some.injEq]
        exact ⟨by change eVBar (j₁ x) = eVBar (j₁ (eBar.symm (eBar x))); simp,
               by change eVBar (j₁ y) = eVBar (j₁ (eBar.symm (eBar y))); simp⟩
    have hcomm_τ : ∀ Q : Affine.Point (E⁄(AlgebraicClosure V₁)),
        ψV (Affine.Point.map (W' := E) (τ₁.restrictScalars K₁).toAlgHom Q) =
          Affine.Point.map (W' := E₂) (τ₂.restrictScalars K₂).toAlgHom (ψV Q) := by
      intro Q
      cases Q with
      | zero =>
        change ψV (Affine.Point.map (W' := E) (τ₁.restrictScalars K₁).toAlgHom 0) =
          Affine.Point.map (W' := E₂) (τ₂.restrictScalars K₂).toAlgHom (ψV 0)
        rw [Affine.Point.map_zero, hψV0, Affine.Point.map_zero]
      | some x y h =>
        obtain ⟨h₁, hψVQ⟩ := hψV_some x y h
        rw [hψVQ, Affine.Point.map_some, Affine.Point.map_some]
        obtain ⟨h₂, hψVτQ⟩ := hψV_some ((τ₁.restrictScalars K₁).toAlgHom x)
          ((τ₁.restrictScalars K₁).toAlgHom y) _
        rw [hψVτQ, Affine.Point.some.injEq]
        exact ⟨(hφV_eq τ₁ x).symm, (hφV_eq τ₁ y).symm⟩
    apply ψV.injective
    rw [hcomm_j, ψ.apply_symm_apply, heq₂, map_sub, hcomm_τ, ψV.apply_symm_apply]
  let fQ : K₁ ≃ₐ[ℚ] K₂ := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ by simp)
  let eR : 𝓞 K₁ ≃+* 𝓞 K₂ := (fQ.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  have heR : ∀ a : 𝓞 K₁, e (algebraMap (𝓞 K₁) K₁ a) = algebraMap (𝓞 K₂) K₂ (eR a) := fun _ ↦ rfl
  let wEquiv := HeightOneSpectrum.equivOfRingEquiv eR
  let fwdC : locallyTrivialCocycles E → locallyTrivialCocycles E₂ := fun c ↦
    ⟨fun τ ↦ ψ (c.val (φ.symm τ)),
      ⟨fun P ↦ by
        have hpre : {τ | ψ (c.val (φ.symm τ)) = P} = φ.symm ⁻¹' {σ | c.val σ = ψ.symm P} := by
          ext τ
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          exact ⟨fun h ↦ by rw [← h, ψ.symm_apply_apply], fun h ↦ by rw [h, ψ.apply_symm_apply]⟩
        rw [hpre]
        exact (c.prop.1 (ψ.symm P)).preimage hφ_inv_cont,
      fun σ τ ↦ by
        change ψ (c.val (φ.symm (σ * τ))) = ψ (c.val (φ.symm σ)) +
          Affine.Point.map (W' := E₂) σ.toAlgHom (ψ (c.val (φ.symm τ)))
        rw [map_mul, c.prop.2.1, map_add, hψ_gal, φ.apply_symm_apply],
      fun v₂ ↦ by
        obtain ⟨v₁, eV, heV⟩ := exists_infinitePlace_completion_ringEquiv e v₂
        exact hloc_fwd v₁.Completion v₂.Completion eV heV c.val (c.prop.2.2.1 v₁),
      fun v₂ ↦ by
        obtain ⟨v₁, rfl⟩ := wEquiv.surjective v₂
        obtain ⟨eV, _, heV, _⟩ := adicCompletion_transport e eR heR v₁
        exact hloc_fwd (v₁.adicCompletion K₁) ((wEquiv v₁).adicCompletion K₂) eV heV c.val
          (c.prop.2.2.2 v₁)⟩⟩
  let bwdC : locallyTrivialCocycles E₂ → locallyTrivialCocycles E := fun c ↦
    ⟨fun σ ↦ ψ.symm (c.val (φ σ)),
      ⟨fun P ↦ by
        have hpre : {σ | ψ.symm (c.val (φ σ)) = P} = φ ⁻¹' {τ | c.val τ = ψ P} := by
          ext σ
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          exact ⟨fun h ↦ by rw [← h, ψ.apply_symm_apply], fun h ↦ by rw [h, ψ.symm_apply_apply]⟩
        rw [hpre]
        exact (c.prop.1 (ψ P)).preimage hφ_cont,
      fun σ τ ↦ by
        change ψ.symm (c.val (φ (σ * τ))) = ψ.symm (c.val (φ σ)) +
          Affine.Point.map (W' := E) σ.toAlgHom (ψ.symm (c.val (φ τ)))
        rw [map_mul, c.prop.2.1, map_add, hψ_symm_gal, φ.symm_apply_apply],
      fun v₁ ↦ by
        obtain ⟨v₂, eV, heV⟩ := exists_infinitePlace_completion_ringEquiv e.symm v₁
        have heV' : ∀ x : K₁, eV.symm (algebraMap K₁ v₁.Completion x) =
            algebraMap K₂ v₂.Completion (e x) := by
          intro x
          apply eV.injective
          rw [eV.apply_symm_apply, heV, e.symm_apply_apply]
        exact hloc_bwd v₁.Completion v₂.Completion eV.symm heV' c.val (c.prop.2.2.1 v₂),
      fun v₁ ↦ by
        obtain ⟨eV, _, heV, _⟩ := adicCompletion_transport e eR heR v₁
        exact hloc_bwd (v₁.adicCompletion K₁) ((wEquiv v₁).adicCompletion K₂) eV heV c.val
          (c.prop.2.2.2 (wEquiv v₁))⟩⟩
  let fwd : sha E → sha E₂ :=
    Quot.lift (fun c ↦ Quot.mk _ (fwdC c)) fun c d hcd ↦ by
      apply Quot.sound
      rcases hcd with ⟨P, hP⟩
      refine ⟨ψ P, fun τ ↦ ?_⟩
      change ψ (c.val (φ.symm τ)) - ψ (d.val (φ.symm τ)) =
        Affine.Point.map (W' := E₂) τ.toAlgHom (ψ P) - ψ P
      rw [← map_sub, hP (φ.symm τ), map_sub, hψ_gal, φ.apply_symm_apply]
  let bwd : sha E₂ → sha E :=
    Quot.lift (fun c ↦ Quot.mk _ (bwdC c)) fun c d hcd ↦ by
      apply Quot.sound
      rcases hcd with ⟨P, hP⟩
      refine ⟨ψ.symm P, fun σ ↦ ?_⟩
      change ψ.symm (c.val (φ σ)) - ψ.symm (d.val (φ σ)) =
        Affine.Point.map (W' := E) σ.toAlgHom (ψ.symm P) - ψ.symm P
      rw [← map_sub, hP (φ σ), map_sub, hψ_symm_gal, φ.symm_apply_apply]
  refine ⟨⟨fwd, bwd, ?_, ?_⟩⟩
  · intro x
    refine Quot.inductionOn x fun c ↦ ?_
    change Quot.mk _ (bwdC (fwdC c)) = Quot.mk _ c
    congr 1
    apply Subtype.ext
    funext σ
    change ψ.symm (ψ (c.val (φ.symm (φ σ)))) = c.val σ
    simp
  · intro y
    refine Quot.inductionOn y fun c ↦ ?_
    change Quot.mk _ (fwdC (bwdC c)) = Quot.mk _ c
    congr 1
    apply Subtype.ext
    funext τ
    change ψ (ψ.symm (c.val (φ (φ.symm τ)))) = c.val τ
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.lean (via LTS Wiki)
section LSeriesTransport

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

/-- Bijection on affine nonsingular points induced by a `VariableChange` over a field. -/
private lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    -- (mk 1 x 0 y * C) = ⟨u, 0, s, 0⟩ * (mk 1 (u^2 x + r) 0 (u^3 y + s u^2 x + t))
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

/-- The split-multiplicative quadratic polynomial transforms by `u⁻⁶ · Q(u T + s)`. -/
private lemma splitPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    let Q (E : WeierstrassCurve F) : Polynomial F :=
      Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
        Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)
    Q (C • W) = Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) := by
  intro Q
  have hcomp :
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) =
      Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
      Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [Q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, map_add, map_sub, map_mul,
      map_pow, map_ofNat, Polynomial.ofNat_comp]
    ring
  rw [hcomp]
  have hrhs :
      Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
        (Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
        Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
          (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) =
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2)) * Polynomial.X ^ 2 +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F)))) *
        Polynomial.X +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hrhs]
  have h0 : -((54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [b₂, b₄, b₆, c₄, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    ring
  have h1 : (C • W).a₁ * (C • W).c₄ =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) := by
    simp only [variableChange_a₁, variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
    ring
  have h2 : (C • W).c₄ = ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2) := by
    simp only [variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
  have hQ : Q (C • W) =
      Polynomial.C ((C • W).c₄) * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X +
      Polynomial.C (-(54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) := by
    simp only [Q, map_neg, sub_eq_add_neg]
  rw [hQ, h0, h1, h2]


private lemma localPolynomial_eq_of_isMinimal {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    letI q : ℤ := Nat.card (ResidueField R)
    letI a₁ : ℤ := q + 1 - (Nat.card (W.reduction R).toAffine.Point)
    letI a₂ : ℤ := q + 1 - (Nat.card ((C • W).reduction R).toAffine.Point)
    (if W.HasGoodReduction R then 1 - Polynomial.C a₁ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if (C • W).HasGoodReduction R then 1 - Polynomial.C a₂ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if (C • W).HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if (C • W).HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  have hW_int : IsIntegral R W := inferInstance
  have hCW_int : IsIntegral R (C • W) := inferInstance
  have hΔ_le1 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
    have hm := hW.val_Δ_maximal.2 hCW_int
    simp only [one_smul] at hm
    have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
      rcases le_total (valuation_Δ_aux R (C • W)) (valuation_Δ_aux R W) with h | h
      · exact h
      · exact hm h
    rw [← valuation_Δ_aux_eq_of_isIntegral R, ← valuation_Δ_aux_eq_of_isIntegral R]
    exact hle
  have hΔ_le2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ := by
    have hinv : C⁻¹ • (C • W) = W := inv_smul_smul C W
    have hinv_int : IsIntegral R (C⁻¹ • (C • W)) := hinv.symm ▸ hW_int
    have hm := hCW.val_Δ_maximal.2 hinv_int
    simp only [one_smul] at hm
    have hle : valuation_Δ_aux R (C⁻¹ • (C • W)) ≤ valuation_Δ_aux R (C • W) := by
      rcases le_total (valuation_Δ_aux R (C⁻¹ • (C • W))) (valuation_Δ_aux R (C • W)) with h | h
      · exact h
      · exact hm h
    let _ := hinv_int
    conv_lhs => rw [← hinv]
    rw [← valuation_Δ_aux_eq_of_isIntegral R, ← valuation_Δ_aux_eq_of_isIntegral R]
    exact hle
  have hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := le_antisymm hΔ_le1 hΔ_le2
  have hΔ0 : W.Δ ≠ 0 := by
    rw [← W.coe_Δ']
    exact W.Δ'.ne_zero
  have hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) = 1 := by
    have hval := hΔ.symm
    rw [variableChange_Δ, map_mul, map_pow] at hval
    have Hcancel : 1 * (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ =
        (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K) ^ 12 *
          (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
      simpa only [one_mul] using hval
    have H := mul_right_cancel₀ (((IsDiscreteValuationRing.maximalIdeal R).valuation K).ne_zero_iff.mpr hΔ0) Hcancel
    have H' := (pow_eq_one_iff_of_nonneg
      (zero_le (a := (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K)))
      (by decide : (12 : ℕ) ≠ 0)).mp H.symm
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at H'
    exact H'
  have hA : (integralModel R W)⁄K = W := baseChange_integralModel_eq R W
  have hB : (integralModel R (C • W))⁄K = C • W := baseChange_integralModel_eq R (C • W)
  obtain ⟨CR, hCR⟩ := integralModels_variableChange_of_discr_val_eq
    (integralModel R W) (integralModel R (C • W)) C (by rw [hA, hB]) (by rw [hA]; exact hΔ0)
    (by rw [hA, hB]; exact hΔ.symm)
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, ← hCR, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hc4 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).c₄ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  have hmult : W.HasMultiplicativeReduction R ↔ (C • W).HasMultiplicativeReduction R := by
    simp only [hasMultiplicativeReduction_iff, hW, hCW, true_and, hΔ, hc4]
  have hsplit : W.HasSplitMultiplicativeReduction R ↔ (C • W).HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : ∀ E : WeierstrassCurve R,
        Polynomial.map (algebraMap R (ResidueField R))
          (Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
            Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)) =
        Polynomial.C (E.map (residue R)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((E.map (residue R)).a₁ * (E.map (residue R)).c₄) * Polynomial.X -
          Polynomial.C (54 * (E.map (residue R)).b₆ -
            3 * (E.map (residue R)).b₂ * (E.map (residue R)).b₄ +
            (E.map (residue R)).a₂ * (E.map (residue R)).c₄) := by
      intro E
      have hres : algebraMap R (ResidueField R) = residue R := rfl
      rw [hres]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap, hmap]
    change Polynomial.Splits _ ↔ Polynomial.Splits _
    have hpoly := splitPoly_variableChange (W.reduction R) Cκ
    have hred' : (integralModel R (C • W)).map (residue R) = Cκ • (integralModel R W).map (residue R) := hred
    rw [hred']
    dsimp only [reduction] at hpoly
    rw [hpoly]
    have hdeg_lin : ∀ a b : ResidueField R,
        (Polynomial.C a * Polynomial.X + Polynomial.C b).degree ≤ 1 := fun a b => by
      have h1 : (Polynomial.C a * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans <| by
          have hC : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
          have hX : (Polynomial.X : Polynomial (ResidueField R)).degree ≤ 1 := Polynomial.degree_X_le
          simpa using add_le_add hC hX
      exact (Polynomial.degree_add_le _ _).trans
        (max_le h1 (Polynomial.degree_C_le.trans (by norm_num)))
    constructor
    · intro hs
      have h1 := Polynomial.Splits.comp_of_degree_le_one hs
        (hdeg_lin (Cκ.u : ResidueField R) Cκ.s)
      exact (Polynomial.Splits.C _).mul h1
    · intro hs
      have h1 : (Polynomial.C (W.reduction R).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W.reduction R).a₁ * (W.reduction R).c₄) * Polynomial.X -
            Polynomial.C (54 * (W.reduction R).b₆ - 3 * (W.reduction R).b₂ * (W.reduction R).b₄ +
              (W.reduction R).a₂ * (W.reduction R).c₄)).comp
            (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s) |>.Splits := by
        have hmul := (Polynomial.Splits.C ((Cκ.u : ResidueField R) ^ 6)).mul hs
        have hcancel : Polynomial.C ((Cκ.u : ResidueField R) ^ 6) *
            Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) ^ 6 : ResidueField R) = 1 := by
          rw [← Polynomial.C_mul, ← mul_pow, Cκ.u.mul_inv, one_pow, map_one]
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      have hinv := Polynomial.Splits.comp_of_degree_le_one h1
        (hdeg_lin ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R)
          (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s))
      have hcancel : (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s).comp
          (Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Polynomial.X +
            Polynomial.C (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s)) =
          Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have hu' : (Cκ.u : ResidueField R) * (Cκ.u⁻¹ : (ResidueField R)ˣ) = 1 := Cκ.u.mul_inv
        rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, hu', map_one, one_mul, ← Polynomial.C_mul]
        have : (Cκ.u : ResidueField R) * (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s) +
            Cκ.s = 0 := by linear_combination -Cκ.s * hu'
        rw [add_assoc, ← Polynomial.C_add, this, map_zero, add_zero]
      rwa [Polynomial.comp_assoc, hcancel, Polynomial.comp_X] at hinv
  simp only [hgood, hsplit, hmult, hcard]

private lemma localPolynomial_eq_of_isMinimal_eq {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve K) [hE : W₁.IsElliptic] [hW₁ : IsMinimal R W₁] [hW₂ : IsMinimal R W₂]
    (C : WeierstrassCurve.VariableChange K) (hEq : W₂ = C • W₁) :
    (if W₁.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₁.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W₁.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W₁.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if W₂.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₂.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W₂.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W₂.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  subst hEq
  exact localPolynomial_eq_of_isMinimal (W := W₁) (C := C) (hE := hE) (hW := hW₁) (hCW := hW₂)

private lemma localEulerFactor_map_eq {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁]
    [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    {K₁ K₂ : Type*} [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, eK (algebraMap R₁ K₁ r) = algebraMap R₂ K₂ (eR r))
    (W : WeierstrassCurve K₁) [hE : W.IsElliptic] :
    (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
  have hcomm_symm : ∀ r : R₂, eK.symm (algebraMap R₂ K₂ r) = algebraMap R₁ K₁ (eR.symm r) := by
    intro r
    apply eK.injective
    rw [eK.apply_symm_apply, hcomm, eR.apply_symm_apply]
  have heq_max : HeightOneSpectrum.equivOfRingEquiv eR (IsDiscreteValuationRing.maximalIdeal R₁) =
      IsDiscreteValuationRing.maximalIdeal R₂ := by
    apply HeightOneSpectrum.ext
    rw [heightOne_asIdeal_map]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eR
  have hval : ∀ x : K₁,
      (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂ (eK.toRingHom x) =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ x := by
    intro x
    have hv := adicValuation_eq_of_ringEquiv eR eK hcomm (IsDiscreteValuationRing.maximalIdeal R₁) x
    rwa [heq_max] at hv
  have hint_iff : ∀ E : WeierstrassCurve K₁, IsIntegral R₁ E ↔ IsIntegral R₂ (E.map eK.toRingHom) := by
    intro E
    constructor
    · intro hI
      exact isIntegral_map_of_commute eR.toRingHom eK.toRingHom (RingHom.ext hcomm) hI
    · intro hI
      have h1 : (E.map eK.toRingHom).map eK.symm.toRingHom = E := by
        rw [WeierstrassCurve.map_map]
        have hcomp : eK.symm.toRingHom.comp eK.toRingHom = RingHom.id K₁ := by ext x; simp
        rw [hcomp, WeierstrassCurve.map_id]
      have h2 := isIntegral_map_of_commute eR.symm.toRingHom eK.symm.toRingHom (RingHom.ext hcomm_symm) hI
      rwa [h1] at h2
  set W₁ := W.minimal R₁ with hW₁_def
  have hW₁_min : IsMinimal R₁ W₁ := inferInstance
  have hW₁_int : IsIntegral R₁ W₁ := inferInstance
  have hW₁_map_int : IsIntegral R₂ (W₁.map eK.toRingHom) := (hint_iff W₁).mp hW₁_int
  have hW₁_map_min : IsMinimal R₂ (W₁.map eK.toRingHom) := by
    refine ⟨⟨by simpa [one_smul] using hW₁_map_int, ?_⟩⟩
    intro C₂ hC₂ hle
    have hC₁_int : IsIntegral R₁ (C₂.map eK.symm.toRingHom • W₁) := by
      rw [hint_iff, ← WeierstrassCurve.map_variableChange]
      have : (C₂.map eK.symm.toRingHom).map eK.toRingHom = C₂ := by
        ext <;> simp [VariableChange.map]
      rw [this]
      exact hC₂
    have hval_C : (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂ (C₂ • W₁.map eK.toRingHom).Δ =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ (C₂.map eK.symm.toRingHom • W₁).Δ := by
      have : (C₂.map eK.symm.toRingHom • W₁).map eK.toRingHom = C₂ • W₁.map eK.toRingHom := by
        rw [← WeierstrassCurve.map_variableChange]
        congr 1
        ext <;> simp [VariableChange.map]
      rw [← this, WeierstrassCurve.map_Δ, hval]
    have hval_1 : (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂
          ((1 : VariableChange K₂) • W₁.map eK.toRingHom).Δ =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ ((1 : VariableChange K₁) • W₁).Δ := by
      simp only [one_smul, WeierstrassCurve.map_Δ, hval]
    have hle1 : valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) ≤
        valuation_Δ_aux R₁ (C₂.map eK.symm.toRingHom • W₁) := by
      change (valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) : WithZero (Multiplicative ℤ)) ≤ _
      have hle' : (valuation_Δ_aux R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) :
          WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R₂ (C₂ • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) := hle
      have h1' : IsIntegral R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) := by
        simpa [one_smul] using hW₁_map_int
      have h1'' : IsIntegral R₁ ((1 : VariableChange K₁) • W₁) := by simpa [one_smul] using hW₁_int
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1'),
        valuation_Δ_aux_eq_of_isIntegral (hW := hC₂), hval_1, hval_C] at hle'
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1''),
        valuation_Δ_aux_eq_of_isIntegral (hW := hC₁_int)]
      exact hle'
    have hge1 := hW₁_min.val_Δ_maximal.2 hC₁_int hle1
    change (valuation_Δ_aux R₂ (C₂ • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) ≤ _
    have hge1' : (valuation_Δ_aux R₁ (C₂.map eK.symm.toRingHom • W₁) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) : WithZero (Multiplicative ℤ)) := hge1
    have h1' : IsIntegral R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) := by
      simpa [one_smul] using hW₁_map_int
    have h1'' : IsIntegral R₁ ((1 : VariableChange K₁) • W₁) := by simpa [one_smul] using hW₁_int
    rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1''),
      valuation_Δ_aux_eq_of_isIntegral (hW := hC₁_int)] at hge1'
    rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1'),
      valuation_Δ_aux_eq_of_isIntegral (hW := hC₂), hval_1, hval_C]
    exact hge1'
  set C₁ := (W.exists_isMinimal R₁).choose
  set C₂ := ((W.map eK.toRingHom).exists_isMinimal R₂).choose
  set W₂ := (W.map eK.toRingHom).minimal R₂
  have hW₁_ell : (W₁.map eK.toRingHom).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, hW₁_def, WeierstrassCurve.minimal,
      WeierstrassCurve.variableChange_Δ]
    exact (((Units.isUnit _).pow 12).mul (W.isElliptic_iff.mp hE)).map eK.toRingHom
  have hW₂_eq : W₂ = (C₂ * (C₁.map eK.toRingHom)⁻¹) • (W₁.map eK.toRingHom) := by
    change C₂ • (W.map eK.toRingHom) = (C₂ * (C₁.map eK.toRingHom)⁻¹) • ((C₁ • W).map eK.toRingHom)
    rw [← WeierstrassCurve.map_variableChange, mul_smul, inv_smul_smul]
  have hpoly_min := localPolynomial_eq_of_isMinimal_eq (R := R₂)
    (W₁ := W₁.map eK.toRingHom) (W₂ := W₂) (C := C₂ * (C₁.map eK.toRingHom)⁻¹)
    (hE := hW₁_ell) (hW₁ := hW₁_map_min) hW₂_eq
  have : IsLocalHom eR.toRingHom :=
    ⟨fun a ha => by
      obtain ⟨u, hu⟩ := ha
      exact isUnit_iff_exists_inv.mpr ⟨eR.symm (u⁻¹ : R₂ˣ),
        eR.injective (by simp [hu])⟩⟩
  set eκ : ResidueField R₁ ≃+* ResidueField R₂ := ResidueField.mapEquiv eR
  have hq : Nat.card (ResidueField R₂) = Nat.card (ResidueField R₁) :=
    Nat.card_congr eκ.symm.toEquiv
  have hIM : integralModel R₂ (W₁.map eK.toRingHom) = (integralModel R₁ W₁).map eR.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R₂ K₂)
    change (integralModel R₂ (W₁.map eK.toRingHom))⁄K₂ =
      ((integralModel R₁ W₁).map eR.toRingHom).map (algebraMap R₂ K₂)
    rw [baseChange_integralModel_eq, WeierstrassCurve.map_map]
    conv_lhs => rw [← baseChange_integralModel_eq R₁ W₁]
    change ((integralModel R₁ W₁).map (algebraMap R₁ K₁)).map eK.toRingHom = _
    rw [WeierstrassCurve.map_map]
    congr 1
    ext r
    exact hcomm r
  have hred : (W₁.map eK.toRingHom).reduction R₂ = (W₁.reduction R₁).map eκ.toRingHom := by
    simp only [reduction, hIM, WeierstrassCurve.map_map]
    rfl
  have hcard : Nat.card ((W₁.map eK.toRingHom).reduction R₂).toAffine.Point =
      Nat.card (W₁.reduction R₁).toAffine.Point := by
    rw [hred]
    refine Nat.card_congr
      { toFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (eκ.symm x) (eκ.symm y) <| by
              have hx : eκ.toRingHom (eκ.symm x) = x := eκ.apply_symm_apply x
              have hy : eκ.toRingHom (eκ.symm y) = y := eκ.apply_symm_apply y
              rw [← hx, ← hy] at h
              exact (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.reduction R₁).toAffine)
                eκ.injective (eκ.symm x) (eκ.symm y)).mp h
        invFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (eκ x) (eκ y) <|
              (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.reduction R₁).toAffine)
                eκ.injective x y).mpr h
        left_inv := fun P => by cases P <;> simp [eκ.apply_symm_apply]
        right_inv := fun P => by cases P <;> simp [eκ.symm_apply_apply] }
  have hgood : (W₁.map eK.toRingHom).HasGoodReduction R₂ ↔ W₁.HasGoodReduction R₁ := by
    simp only [hasGoodReduction_iff, hW₁_map_min, hW₁_min, true_and, WeierstrassCurve.map_Δ, hval]
  have hmult : (W₁.map eK.toRingHom).HasMultiplicativeReduction R₂ ↔
      W₁.HasMultiplicativeReduction R₁ := by
    simp only [hasMultiplicativeReduction_iff, hW₁_map_min, hW₁_min, true_and,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, hval]
  have hsplit : (W₁.map eK.toRingHom).HasSplitMultiplicativeReduction R₂ ↔
      W₁.HasSplitMultiplicativeReduction R₁ := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : Polynomial.map (algebraMap R₂ (ResidueField R₂))
        (Polynomial.C (integralModel R₂ (W₁.map eK.toRingHom)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((integralModel R₂ (W₁.map eK.toRingHom)).a₁ *
            (integralModel R₂ (W₁.map eK.toRingHom)).c₄) * Polynomial.X -
          Polynomial.C (54 * (integralModel R₂ (W₁.map eK.toRingHom)).b₆ -
            3 * (integralModel R₂ (W₁.map eK.toRingHom)).b₂ *
              (integralModel R₂ (W₁.map eK.toRingHom)).b₄ +
            (integralModel R₂ (W₁.map eK.toRingHom)).a₂ *
              (integralModel R₂ (W₁.map eK.toRingHom)).c₄)) =
        Polynomial.map eκ.toRingHom (Polynomial.map (algebraMap R₁ (ResidueField R₁))
          (Polynomial.C (integralModel R₁ W₁).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((integralModel R₁ W₁).a₁ * (integralModel R₁ W₁).c₄) * Polynomial.X -
            Polynomial.C (54 * (integralModel R₁ W₁).b₆ -
              3 * (integralModel R₁ W₁).b₂ * (integralModel R₁ W₁).b₄ +
              (integralModel R₁ W₁).a₂ * (integralModel R₁ W₁).c₄))) := by
      have hres1 : algebraMap R₁ (ResidueField R₁) = residue R₁ := rfl
      have hres2 : algebraMap R₂ (ResidueField R₂) = residue R₂ := rfl
      rw [hres1, hres2, Polynomial.map_map, hIM]
      have hcomp : eκ.toRingHom.comp (residue R₁) = (residue R₂).comp eR.toRingHom := by
        ext r; exact ResidueField.map_residue eR.toRingHom r
      rw [hcomp, ← Polynomial.map_map]
      congr 1
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap]
    exact ⟨fun hs => by
      have := hs.map eκ.symm.toRingHom
      have hcomp : eκ.symm.toRingHom.comp eκ.toRingHom = RingHom.id _ := by ext x; simp
      rwa [Polynomial.map_map, hcomp, Polynomial.map_id] at this,
      fun hs => hs.map eκ.toRingHom⟩
  have hpoly : (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
    unfold WeierstrassCurve.localPolynomial
    rw [← hpoly_min]
    simp only [hgood, hsplit, hmult, hq, hcard]
    rfl
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hq, hpoly]

private lemma LFunction_map_eq {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂)
    (W : WeierstrassCurve K₁) [hE : W.IsElliptic] :
    (W.map e.toRingHom).LFunction = W.LFunction := by
  let f : K₁ ≃ₐ[ℚ] K₂ := AlgEquiv.ofRingEquiv (f := e) (fun _ ↦ by simp)
  let eR : 𝓞 K₁ ≃+* 𝓞 K₂ := (f.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  let eP := HeightOneSpectrum.equivOfRingEquiv eR
  have hlocal : ∀ v : HeightOneSpectrum (𝓞 K₁),
      ((W.map e.toRingHom).baseChange ((eP v).adicCompletion K₂)).localEulerFactor
          ((eP v).adicCompletionIntegers K₂) =
        (W.baseChange (v.adicCompletion K₁)).localEulerFactor (v.adicCompletionIntegers K₁) := by
    intro v
    obtain ⟨ev, eI, hV, hI⟩ := adicCompletion_transport e eR (fun _ ↦ rfl) v
    have hbc_eq : (W.map e.toRingHom).baseChange ((eP v).adicCompletion K₂) =
        (W.baseChange (v.adicCompletion K₁)).map ev.toRingHom := by
      change (W.map e.toRingHom).map (algebraMap K₂ ((eP v).adicCompletion K₂)) =
        (W.map (algebraMap K₁ (v.adicCompletion K₁))).map ev.toRingHom
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      exact congrArg W.map (RingHom.ext hV).symm
    have hEll_v : (W.baseChange (v.adicCompletion K₁)).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      exact (W.isElliptic_iff.mp hE).map _
    rw [hbc_eq]
    exact localEulerFactor_map_eq eI ev hI (W.baseChange (v.adicCompletion K₁)) (hE := hEll_v)
  let _ : UniformSpace (ArithmeticFunction ℤ) :=
    let _ : UniformSpace ℤ := ⊥
    .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  unfold WeierstrassCurve.LFunction ArithmeticFunction.eulerProduct
  rw [← eP.tprod_eq]
  congr 1
  funext v
  exact hlocal v

end LSeriesTransport


private lemma regulator_reindex {K : Type*} [Field K] [NumberField K] {E : Affine K}
    {r₁ r₂ : ℕ} (h : r₁ = r₂) (P : Fin r₁ → E.Point) :
    regulator (fun i : Fin r₂ ↦ P (Fin.cast h.symm i)) = regulator P := by
  subst h
  rfl

private lemma point_baseChange_bijective {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (e : K₁ ≃+* K₂) (E : Affine K₁) :
    letI : Algebra K₁ K₂ := e.toRingHom.toAlgebra
    Function.Bijective (Affine.Point.baseChange K₁ K₂ (W' := E)) := by
  let _ : Algebra K₁ K₂ := e.toRingHom.toAlgebra
  refine ⟨Affine.Point.map_injective _, fun P ↦ ?_⟩
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    have h' : (E⁄K₁).toAffine.Nonsingular (e.symm x) (e.symm y) := by
      have hns := (E.baseChange_nonsingular (A := K₁) (B := K₂) (f := Algebra.ofId K₁ K₂)
        e.injective (e.symm x) (e.symm y)).mp
      exact hns (by simpa [Algebra.ofId_apply, RingHom.algebraMap_toAlgebra, hx, hy] using h)
    refine ⟨Affine.Point.some (e.symm x) (e.symm y) h', ?_⟩
    simp only [Affine.Point.baseChange, Affine.Point.map_some, Affine.Point.some.injEq,
      Algebra.ofId_apply, RingHom.algebraMap_toAlgebra]
    exact ⟨hx, hy⟩

private lemma finite_sha_of_trailing_eq {K : Type*} [Field K] [NumberField K]
    (E : Affine K) (L : ℂ → ℂ) (hMero : Meromorphic L)
    (hOrd : meromorphicOrderAt L 1 = Module.finrank ℤ E.Point)
    (P : Fin (Module.finrank ℤ E.Point) → E.Point)
    (hTrail : meromorphicTrailingCoeffAt L 1 =
      ((period E * regulator P * Nat.card (sha E) * tamagawaProduct E.toProjective /
        (Real.sqrt |(discr K : ℝ)| * (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ)) :
    Finite (sha E) := by
  have hord_ne : meromorphicOrderAt L 1 ≠ ⊤ := by
    rw [hOrd]
    exact WithTop.coe_ne_top
  have hne_c : meromorphicTrailingCoeffAt L 1 ≠ 0 :=
    (hMero 1).meromorphicTrailingCoeffAt_ne_zero hord_ne
  rw [hTrail] at hne_c
  have hne_r : (period E * regulator P * Nat.card (sha E) * tamagawaProduct E.toProjective /
      (Real.sqrt |(discr K : ℝ)| * (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) ≠ 0 :=
    fun hz ↦ hne_c (by simp [hz])
  have hcard_ne : Nat.card (sha E) ≠ 0 := by
    intro h0
    apply hne_r
    simp [h0]
  exact Nat.finite_of_card_ne_zero hcard_ne

private lemma strongBSD_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂) (E : Affine K₁) [hE : E.IsElliptic]
    (L : ℂ → ℂ) (hMero : Meromorphic L)
    (hEq : ∀ s : ℂ, 3 / 2 < s.re → L s = (E.map e.toRingHom).LSeries s)
    (hOrd : meromorphicOrderAt L 1 = Module.finrank ℤ (E.map e.toRingHom).toAffine.Point)
    (hFinSha : Finite (sha (E.map e.toRingHom)))
    (b₂ : Module.Basis (Fin (Module.finrank ℤ (E.map e.toRingHom).toAffine.Point)) ℤ
      ((E.map e.toRingHom).toAffine.Point ⧸ Submodule.torsion ℤ (E.map e.toRingHom).toAffine.Point))
    (P₂ : Fin (Module.finrank ℤ (E.map e.toRingHom).toAffine.Point) →
      (E.map e.toRingHom).toAffine.Point)
    (hP₂ : ∀ i, (Submodule.torsion ℤ (E.map e.toRingHom).toAffine.Point).mkQ (P₂ i) = b₂ i)
    (hTrail : meromorphicTrailingCoeffAt L 1 =
      ((period (E.map e.toRingHom) * regulator P₂ * Nat.card (sha (E.map e.toRingHom)) *
        tamagawaProduct (E.map e.toRingHom).toProjective /
        (Real.sqrt |(discr K₂ : ℝ)| *
          (Nat.card (AddCommGroup.torsion (E.map e.toRingHom).toAffine.Point) : ℝ) ^ 2) : ℝ) : ℂ)) :
    ∃ L' : ℂ → ℂ, Meromorphic L' ∧ (∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) ∧
      meromorphicOrderAt L' 1 = Module.finrank ℤ E.Point ∧ Finite (sha E) ∧
      ∃ (b : Module.Basis (Fin (Module.finrank ℤ E.Point)) ℤ
          (E.Point ⧸ Submodule.torsion ℤ E.Point)) (P : Fin (Module.finrank ℤ E.Point) → E.Point),
        (∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i) ∧
        meromorphicTrailingCoeffAt L' 1 =
          ((period E * regulator P * Nat.card (sha E) * tamagawaProduct E.toProjective /
            (Real.sqrt |(discr K₁ : ℝ)| * (Nat.card (AddCommGroup.torsion E.Point) : ℝ) ^ 2) : ℝ) : ℂ) := by
  let _ : Algebra K₁ K₂ := e.toRingHom.toAlgebra
  have hL : ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s := by
    intro s hs
    rw [hEq s hs]
    unfold WeierstrassCurve.LSeries
    rw [LFunction_map_eq e E (hE := hE)]
  let ptEquiv : E.Point ≃+ (E.map e.toRingHom).toAffine.Point :=
    AddEquiv.ofBijective (Affine.Point.baseChange K₁ K₂ (W' := E))
      (point_baseChange_bijective e E)
  let ptLin : E.Point ≃ₗ[ℤ] (E.map e.toRingHom).toAffine.Point := ptEquiv.toIntLinearEquiv
  have hfin : Module.finrank ℤ (E.map e.toRingHom).toAffine.Point = Module.finrank ℤ E.Point :=
    ptLin.symm.finrank_eq
  have htors_sub : (Submodule.torsion ℤ (E.map e.toRingHom).toAffine.Point).map ptLin.symm.toLinearMap =
      Submodule.torsion ℤ E.Point := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨r, hry⟩ := hy
      refine ⟨r, ?_⟩
      change (r : ℤ) • ptLin.symm y = 0
      rw [← map_smul]
      exact (congrArg ptLin.symm hry).trans (map_zero _)
    · intro hx
      refine ⟨ptLin x, ?_, ptLin.symm_apply_apply x⟩
      obtain ⟨r, hrx⟩ := hx
      refine ⟨r, ?_⟩
      change (r : ℤ) • ptLin x = 0
      rw [← map_smul]
      exact (congrArg ptLin hrx).trans (map_zero _)
  let qLin' : ((E.map e.toRingHom).toAffine.Point ⧸
        Submodule.torsion ℤ (E.map e.toRingHom).toAffine.Point) ≃ₗ[ℤ]
      (E.Point ⧸ Submodule.torsion ℤ E.Point) :=
    { toFun := Submodule.liftQ _ ((Submodule.torsion ℤ E.Point).mkQ.comp ptLin.symm.toLinearMap) (by
        intro y hy
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [← htors_sub]
        exact ⟨y, hy, rfl⟩)
      invFun := Submodule.liftQ _
        ((Submodule.torsion ℤ (E.map e.toRingHom).toAffine.Point).mkQ.comp ptLin.toLinearMap) (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        obtain ⟨r, hrx⟩ := hx
        refine ⟨r, ?_⟩
        change (r : ℤ) • ptLin x = 0
        rw [← map_smul]
        exact (congrArg ptLin hrx).trans (map_zero _))
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun r a ↦ map_smul _ r a
      left_inv := fun q ↦ Quotient.inductionOn' q fun y ↦ by
        change (Submodule.torsion ℤ _).mkQ (ptLin (ptLin.symm y)) = (Submodule.torsion ℤ _).mkQ y
        rw [ptLin.apply_symm_apply]
      right_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
        change (Submodule.torsion ℤ _).mkQ (ptLin.symm (ptLin x)) = (Submodule.torsion ℤ _).mkQ x
        rw [ptLin.symm_apply_apply] }
  let b₁ : Module.Basis (Fin (Module.finrank ℤ E.Point)) ℤ
      (E.Point ⧸ Submodule.torsion ℤ E.Point) :=
    (b₂.map qLin').reindex (finCongr hfin)
  let P₁ : Fin (Module.finrank ℤ E.Point) → E.Point :=
    fun i ↦ ptEquiv.symm (P₂ (Fin.cast hfin.symm i))
  have hP₁ : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P₁ i) = b₁ i := by
    intro i
    simp only [b₁, P₁, Module.Basis.reindex_apply, Module.Basis.map_apply, finCongr_symm_apply]
    rw [← hP₂ (Fin.cast hfin.symm i)]
    rfl
  have hReg : regulator P₂ = regulator P₁ := by
    have hmap := regulator_map_eq e E P₁
    have harg : (fun i ↦ Affine.Point.baseChange K₁ K₂ (W' := E) (P₁ i)) =
        (fun i ↦ P₂ (Fin.cast hfin.symm i)) := by
      funext i
      exact ptEquiv.apply_symm_apply (P₂ (Fin.cast hfin.symm i))
    rw [harg, regulator_reindex hfin P₂] at hmap
    exact hmap
  obtain ⟨eSha⟩ := sha_equiv_of_ringEquiv e E
  have hFinSha₁ : Finite (sha E) := Finite.of_equiv _ eSha.symm
  have hCardSha : Nat.card (sha (E.map e.toRingHom)) = Nat.card (sha E) :=
    (Nat.card_congr eSha).symm
  have hTorsEquiv : AddCommGroup.torsion E.Point ≃ AddCommGroup.torsion (E.map e.toRingHom).toAffine.Point :=
    { toFun := fun x ↦ ⟨ptEquiv x.1, by
        have hx := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ?_
        rcases hx with ⟨n, hn, hnx⟩
        exact ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩⟩
      invFun := fun y ↦ ⟨ptEquiv.symm y.1, by
        have hy := isOfFinAddOrder_iff_nsmul_eq_zero.mp y.2
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ?_
        rcases hy with ⟨n, hn, hny⟩
        exact ⟨n, hn, by rw [← map_nsmul, hny, map_zero]⟩⟩
      left_inv := fun x ↦ Subtype.ext (ptEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ptEquiv.apply_symm_apply y.1) }
  have hCardTors : Nat.card (AddCommGroup.torsion (E.map e.toRingHom).toAffine.Point) =
      Nat.card (AddCommGroup.torsion E.Point) := (Nat.card_congr hTorsEquiv).symm
  refine ⟨L, hMero, hL, ?_, hFinSha₁, b₁, P₁, hP₁, ?_⟩
  · rwa [hfin] at hOrd
  · rw [hTrail, period_map_eq e E, hReg, hCardSha, tamagawaProduct_map_eq e E,
      ← discr_eq_of_ringEquiv e, hCardTors]

end Transport

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_birch_and_swinnerton_dyer_conjecture.main := by
  intro h1 h2 h3 h4 K _ _ E hE
  let eFin : K ≃ (Fin (Module.finrank ℚ K) → ℚ) := (Module.finBasis ℚ K).equivFun.toEquiv
  have : Small.{0} K := small_of_injective eFin.injective
  let K₀ : Type := Shrink.{0} K
  let eEq : K ≃ K₀ := equivShrink K
  let _ : Field K₀ := eEq.symm.field
  let e : K ≃+* K₀ :=
    { toEquiv := eEq
      map_mul' := fun x y ↦ by
        show eEq (x * y) = eEq (eEq.symm (eEq x) * eEq.symm (eEq y))
        simp
      map_add' := fun x y ↦ by
        show eEq (x + y) = eEq (eEq.symm (eEq x) + eEq.symm (eEq y))
        simp }
  let _ : NumberField K₀ := NumberField.of_ringEquiv K K₀ e
  let E₀ : WeierstrassCurve.Affine K₀ := E.map e.toRingHom
  have hE₀ : E₀.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map e.toRingHom).Δ
    rw [WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hE).map e.toRingHom
  have hFin₀ : Module.Finite ℤ E₀.Point := h1 K₀ E₀
  obtain ⟨L, hMero, hEq₀⟩ := h2 K₀ E₀
  have hOrd₀ : meromorphicOrderAt L 1 = Module.finrank ℤ E₀.Point := h3 K₀ E₀ L hMero hEq₀
  have hQFin : Module.Finite ℤ (E₀.Point ⧸ Submodule.torsion ℤ E₀.Point) := inferInstance
  have hQTorsFree : Module.IsTorsionFree ℤ (E₀.Point ⧸ Submodule.torsion ℤ E₀.Point) := inferInstance
  have hQFree : Module.Free ℤ (E₀.Point ⧸ Submodule.torsion ℤ E₀.Point) :=
    Module.free_of_finite_type_torsion_free'
  have hQRank : Module.finrank ℤ (E₀.Point ⧸ Submodule.torsion ℤ E₀.Point) =
      Module.finrank ℤ E₀.Point :=
    finrank_quotient_eq_of_le_torsion le_rfl
  let b₀ : Module.Basis (Fin (Module.finrank ℤ E₀.Point)) ℤ
      (E₀.Point ⧸ Submodule.torsion ℤ E₀.Point) :=
    Module.finBasisOfFinrankEq ℤ (E₀.Point ⧸ Submodule.torsion ℤ E₀.Point) hQRank
  let P₀ : Fin (Module.finrank ℤ E₀.Point) → E₀.Point := fun i ↦ Quotient.out (b₀ i)
  have hP₀ : ∀ i, (Submodule.torsion ℤ E₀.Point).mkQ (P₀ i) = b₀ i := fun i ↦ Quotient.out_eq (b₀ i)
  have hTrail₀ := h4 K₀ E₀ L hMero hEq₀ hOrd₀ b₀ P₀ hP₀
  have hFinSha₀ : Finite (OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha E₀) :=
    finite_sha_of_trailing_eq E₀ L hMero hOrd₀ P₀ hTrail₀
  exact strongBSD_of_ringEquiv e E L hMero hEq₀ hOrd₀ hFinSha₀ b₀ P₀ hP₀ hTrail₀

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1
