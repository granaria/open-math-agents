import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H1_R1
import Mathlib

-- Credit: @granaria
-- Analytic continuation and central derivatives for rational curves with j = 0 or 1728.
-- Adapted from these merged proofs and reductions:
--   proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean
--   proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.lean
--   reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean (@paulogeyer)
--   reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.lean (@carterleffen)
--   reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.lean (@alex036)

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℤ, B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

def H2 : Prop :=
  ∀ A : ℤ, A ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

namespace OMAHecke
open IsDedekindDomain NumberField ArithmeticFunction

/-- The constant coefficient of the local power series. -/
private theorem constantCoeff_localPowerSeries (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  simp

/-- The local factors of the L-function are multiplicative. -/
private theorem isMultiplicative_localEulerFactor (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  by_cases h : 1 < Nat.card (IsLocalRing.ResidueField R)
  · have hfin : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card _
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _
      (constantCoeff_localPowerSeries R W)
  · have h1 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h, constantCoeff_localPowerSeries]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The L-function of a Weierstrass curve over a number field is multiplicative. -/
private theorem isMultiplicative_LFunction {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _
    fun p ↦ isMultiplicative_localEulerFactor _ _
end OMAHecke

/- Changes of model, absolute convergence and analytic continuation. -/

namespace CMModel

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain.HeightOneSpectrum

private noncomputable def nodePoly {R : Type*} [CommRing R] (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma point_card_change {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let e : F × F ≃ F × F := {
    toFun p := (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := Prod.ext (by simp) (by simp; field_simp; ring)
    right_inv p := by ext <;> (simp; field_simp; ring) }
  have hns (p : F × F) : (C • W).toAffine.Nonsingular p.1 p.2 ↔ W.toAffine.Nonsingular (e p).1 (e p).2 := by
    have h : (⟨1, p.1, 0, p.2⟩ : VariableChange F) * C = ⟨C.u, 0, C.s, 0⟩ * ⟨1, (e p).1, 0, (e p).2⟩ := by
      ext <;> simp [e, VariableChange.mul_def] <;> ring
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← mul_smul, h, mul_smul]
    simp [variableChange_a₆]
  exact Nat.card_congr <| (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv hns).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

private lemma nodePoly_splits_iff {F : Type*} [Field F] (W : WeierstrassCurve F) (V : VariableChange F) :
    (nodePoly (V • W)).Splits ↔ (nodePoly W).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F) (h : (nodePoly U).Splits) :
      (nodePoly (C' • U)).Splits := by
    have hq (a b c u s v : F) :
        C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
        C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
          C (v * (c - a * s ^ 2 - b * s)) := by
      simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
        map_sub, map_pow, map_ofNat]
      ring
    have heq : nodePoly (C' • U) = C ((C'.u : F)⁻¹) ^ 6 * (nodePoly U).comp (C (C'.u : F) * X + C C'.s) := by
      rw [← map_pow, nodePoly, nodePoly, hq]
      simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
        variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
      congr 3 <;> congr 1 <;> (field_simp <;> unfold WeierstrassCurve.c₄ <;> ring)
    rw [heq]
    exact ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one (by compute_degree))
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

private lemma localPolynomial_change (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  classical
  let U := W.minimal R
  let V := (J • W).minimal R
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • U = V := by simp [D, U, V, minimal, mul_smul]
  have : U.IsElliptic := by unfold U minimal; infer_instance
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hle (A : WeierstrassCurve K) [IsMinimal R A] (G : VariableChange K) [IsIntegral R (G • A)] :
      v (G • A).Δ ≤ v A.Δ := by
    have h : valuation_Δ_aux R (G • A) ≤ valuation_Δ_aux R ((1 : VariableChange K) • A) :=
      le_of_not_gt fun h ↦ (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := A))).2 h inferInstance
    rw [one_smul] at h
    change (valuation_Δ_aux R (G • A)).val ≤ (valuation_Δ_aux R A).val at h
    simpa only [valuation_Δ_aux_eq_of_isIntegral] using h
  have hDi : D⁻¹ • V = U := by rw [← hD, inv_smul_smul]
  have : IsIntegral R (D • U) := hD ▸ inferInstance
  have : IsIntegral R (D⁻¹ • V) := hDi ▸ inferInstance
  have hΔD : v (D • U).Δ = v U.Δ :=
    le_antisymm (hle U D) (by simpa only [hDi, hD] using hle V D⁻¹)
  have hΔ : v V.Δ = v U.Δ := hD ▸ hΔD
  rw [variableChange_Δ, map_mul, map_pow] at hΔD
  have huV : v (D.u : K) = 1 := by
    have hp : v ((D.u⁻¹ : Kˣ) : K) ^ 12 = 1 :=
      mul_right_cancel₀ ((map_ne_zero v).mpr U.isUnit_Δ.ne_zero) (by simpa using hΔD)
    simpa [v, Units.val_inv_eq_inv_val] using (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, algebraMap R K (u : R) = (D.u : K) := by
    have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
        ∃ w : Rˣ, algebraMap R K (w : R) = x := by
      obtain ⟨a, ha⟩ := hint
      exact ⟨(notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (ha ▸ hv))).unit, ha⟩
    rcases ValuationRing.isInteger_or_isInteger R (D.u : K) with h | h
    · exact lift D.u huV h
    · obtain ⟨w, hw⟩ := lift D.u⁻¹ (by simpa [v, Units.val_inv_eq_inv_val] using huV)
        (by simpa [Units.val_inv_eq_inv_val] using h)
      exact ⟨w⁻¹, by simp [hw, Units.val_inv_eq_inv_val]⟩
  let UI := U.integralModel R
  let VI := V.integralModel R
  have hw : D • UI⁄K = VI⁄K := by simpa only [UI, VI, baseChange_integralModel_eq] using hD
  obtain ⟨r, hr⟩ : ∃ r : R, algebraMap R K r = D.r := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 4 - (C UI.b₄ * X ^ 2 + C (2 * UI.b₆ + (u : R) ^ 6 * VI.b₆) * X +
        C (UI.b₈ - (u : R) ^ 8 * VI.b₈)), monic_X_pow_sub (by compute_degree; decide), ?_⟩
    have hq : D.r ^ 4 = (UI⁄K).b₄ * D.r ^ 2 + (2 * (UI⁄K).b₆ + (D.u : K) ^ 6 * (D • UI⁄K).b₆) * D.r +
        ((UI⁄K).b₈ - (D.u : K) ^ 8 * (D • UI⁄K).b₈) := by
      rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]; field_simp; ring
    rw [hw] at hq
    simpa [baseChange, hu, map_ofNat] using sub_eq_zero.mpr hq
  have lift2 (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x + algebraMap R K b) :
      ∃ y : R, algebraMap R K y = x :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 2 - (C a * X + C b), monic_X_pow_sub (by compute_degree; decide), by
        simpa using sub_eq_zero.mpr h⟩
  obtain ⟨s, hs⟩ := lift2 D.s (-UI.a₁) (UI.a₂ + 3 * r - (u : R) ^ 2 * VI.a₂) <| by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, hu, hr]
    change _ = _ + (_ - _ * (VI⁄K).a₂)
    rw [← hw, variableChange_a₂, Units.val_inv_eq_inv_val]
    simp only [baseChange, map_a₁, map_a₂]; field_simp; ring
  obtain ⟨t, ht⟩ := lift2 D.t (-UI.a₃ - r * UI.a₁)
      (UI.a₆ + r * UI.a₄ + r ^ 2 * UI.a₂ + r ^ 3 - (u : R) ^ 6 * VI.a₆) <| by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, hu, hr]
    change _ = _ + (_ - _ * (VI⁄K).a₆)
    rw [← hw, variableChange_a₆, Units.val_inv_eq_inv_val]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]; field_simp; ring
  let C' : VariableChange R := ⟨u, r, s, t⟩
  have hC' : C'.map (algebraMap R K) = D := VariableChange.ext (Units.ext hu) hr hs ht
  have hi : C' • UI = VI := WeierstrassCurve.map_injective (IsFractionRing.injective R K) <| by
    change (C' • UI).map (algebraMap R K) = VI⁄K
    rw [← map_variableChange, hC']; exact hw
  have hred : V.reduction R = C'.map (residue R) • U.reduction R := by
    rw [reduction, reduction, map_variableChange, hi]
  have hc4 : v V.c₄ = v U.c₄ := by
    rw [← hD, variableChange_c₄, map_mul, map_pow]
    simp [v, Units.val_inv_eq_inv_val, huV]
  have hU : IsMinimal R U := inferInstance
  have hV : IsMinimal R V := inferInstance
  have hgood : V.HasGoodReduction R ↔ U.HasGoodReduction R := by
    simp [hasGoodReduction_iff, v, hΔ, hU, hV]
  have hmult : V.HasMultiplicativeReduction R ↔ U.HasMultiplicativeReduction R := by
    simp [hasMultiplicativeReduction_iff, v, hΔ, hc4, hU, hV]
  have hsplit : V.HasSplitMultiplicativeReduction R ↔ U.HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ ↦ ?_
    change ((nodePoly VI).map (residue R)).Splits ↔ ((nodePoly UI).map (residue R)).Splits
    have hmap (A : WeierstrassCurve R) : (nodePoly A).map (residue R) = nodePoly (A.map (residue R)) := by
      simp [nodePoly, map_ofNat]
    rw [hmap, hmap]
    change (nodePoly (V.reduction R)).Splits ↔ (nodePoly (U.reduction R)).Splits
    exact hred ▸ nodePoly_splits_iff (U.reduction R) (C'.map (residue R))
  unfold localPolynomial
  simp only [show (J • W).minimal R = V from rfl, show W.minimal R = U from rfl, hgood, hsplit, hmult]
  split_ifs with hg
  · have : (U.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [hred, point_card_change]
  all_goals rfl

private theorem LFunction_change :
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ),
    (C • E).LFunction = E.LFunction := by
  intro (E : WeierstrassCurve ℚ) hE C
  refine congrArg ArithmeticFunction.eulerProduct (funext fun p ↦ ?_)
  have : (E.baseChange (p.adicCompletion ℚ)).IsElliptic := by unfold baseChange; infer_instance
  change ((C • E).map (algebraMap ℚ (p.adicCompletion ℚ))).localEulerFactor
    (p.adicCompletionIntegers ℚ) = _
  rw [← map_variableChange]
  simp only [localEulerFactor, localPowerSeries, localPolynomial_change]
  rfl

end CMModel

/- Absolute convergence of elliptic curve L-series over `ℚ` on `Re s > 3/2`. -/

namespace OMA_WEAKBSD_LS

open Polynomial Finset Filter ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain Real

noncomputable section

private abbrev ℍ := HeightOneSpectrum
private abbrev 𝕄 := IsLocalRing.maximalIdeal
private abbrev 𝕆 := @Nat.card_congr
private abbrev 𝕎 := @Nat.card_eq_fintype_card
private abbrev 𝔻 := @derivative
private abbrev 𝔾 := @algebraMap
private abbrev 𝕍 := @Valued.v
private abbrev 𝕊 := @sum_le_sum_of_subset_of_nonneg
private abbrev 𝔼 := @rpow_le_rpow_of_exponent_le
private abbrev 𝕌 := @sum_add_distrib
private abbrev 𝕁 := @ofPowerSeries
private abbrev Δ := @IsLocalRing.ResidueField
private abbrev Γ := @WeierstrassCurve.Affine
private abbrev α₀ (v : ℍ (𝓞 ℚ)) := v.adicCompletion ℚ
private abbrev ι₀ (v : ℍ (𝓞 ℚ)) := v.adicCompletionIntegers ℚ

section
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private abbrev 𝔸 (v : ℍ R) := v.adicCompletion K
private abbrev 𝕀 (v : ℍ R) := v.adicCompletionIntegers K

private lemma γ₁ (v : ℍ R) : (𝕄 (𝕀 (K := K) v)).comap (𝔾 R (𝕀 (K := K) v)) = v.asIdeal := by
  ext x; rw [Ideal.mem_comap, ← v.valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (𝕍 : Valuation (𝔸 (K := K) v) (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((𝔾 R (𝕀 (K := K) v) x : 𝕀 (K := K) v) : 𝔸 (K := K) v) = ((𝔾 R K x : K) : 𝔸 (K := K) v) from rfl,
    v.valuedAdicCompletion_eq_valuation']

private lemma γ₂ (v : ℍ R) (x : 𝕀 (K := K) v) :
    ∃ a : R, 𝕍 ((x : 𝔸 (K := K) v) - 𝔾 R (𝔸 (K := K) v) a) < 1 := by
  obtain ⟨_, w, z, rfl⟩ := mem_closure_iff_nhds.mp (v.denseRange_algebraMap (K := K) _) _
    (Valued.mem_nhds.mpr ⟨1, fun _ h ↦ by simpa using h⟩ : {z | 𝕍 (z - (x : 𝔸 (K := K) v)) < 1} ∈ nhds _)
  rw [Set.mem_ofPred_eq] at w
  have hz : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = 𝕍 (𝔾 K (𝔸 (K := K) v) z) from (v.valuedAdicCompletion_eq_valuation' z).symm,
      show 𝔾 K (𝔸 (K := K) v) z = (𝔾 K (𝔸 (K := K) v) z - x) + x by ring]
    exact (Valuation.map_add _ _ _).trans (max_le w.le x.2)
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz 1
  refine ⟨a, ?_⟩
  have h1 : 𝕍 (𝔾 K (𝔸 (K := K) v) z - 𝔾 R (𝔸 (K := K) v) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (𝔸 (K := K) v), ← map_sub,
      show 𝕍 (𝔾 K (𝔸 (K := K) v) (z - 𝔾 R K a)) = v.valuation K (z - 𝔾 R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]; simpa using ha
  rw [show (x : 𝔸 (K := K) v) - 𝔾 R (𝔸 (K := K) v) a =
    ((x : 𝔸 (K := K) v) - 𝔾 K (𝔸 (K := K) v) z) + (𝔾 K (𝔸 (K := K) v) z - 𝔾 R (𝔸 (K := K) v) a) by ring]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rwa [Valuation.map_sub_swap] at w) h1)

private def γ₃ (v : ℍ R) : (R ⧸ v.asIdeal) ≃+* (𝕀 (K := K) v ⧸ 𝕄 (𝕀 (K := K) v)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (𝕄 _) (𝔾 R (𝕀 (K := K) v)) (le_of_eq (γ₁ (K := K) v).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective' (le_of_eq (γ₁ (K := K) v))
  · intro y; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨a, ha⟩ := γ₂ (K := K) v x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩; rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    refine (Valuation.mem_maximalIdeal_iff (v := (𝕍 : Valuation (𝔸 (K := K) v) (WithZero (Multiplicative ℤ))))).mpr ?_
    rw [show ((𝔾 R (𝕀 (K := K) v) a - x : 𝕀 (K := K) v) : 𝔸 (K := K) v) = 𝔾 R (𝔸 (K := K) v) a - (x : 𝔸 (K := K) v) from rfl,
      Valuation.map_sub_swap]; exact ha

private lemma γ₄ (v : ℍ (𝓞 ℚ)) : Nat.card (Δ (ι₀ v)) = v.asIdeal.absNorm := 𝕆 (γ₃ (K := ℚ) v).symm.toEquiv

private lemma γ₅ (v : ℍ (𝓞 ℚ)) :
    Nat.Prime v.asIdeal.absNorm ∧ Ideal.map Rat.ringOfIntegersEquiv.toRingHom v.asIdeal = Ideal.span {(v.asIdeal.absNorm : ℤ)} := by
  let e := Rat.ringOfIntegersEquiv; let I : Ideal ℤ := Ideal.map e.toRingHom v.asIdeal
  have hI : I.IsPrime := Ideal.map_isPrime_of_equiv e
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I; set p := g.natAbs
  have hIp : I = Ideal.span {(p : ℤ)} := by rw [hg, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs g
  have h0 : p ≠ 0 := fun h ↦ v.ne_bot ((Ideal.map_eq_bot_iff_of_injective e.injective).mp (show I = ⊥ by rw [hIp, h]; simp))
  have hp : Nat.Prime p := by
    have : Prime (p : ℤ) := by rw [← Ideal.span_singleton_prime (by exact_mod_cast h0)]; exact hIp ▸ hI
    simpa using Int.prime_iff_natAbs_prime.mp this
  have : NeZero p := ⟨h0⟩
  have hn : v.asIdeal.absNorm = p := by
    change Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p
    rw [𝕆 (((Ideal.quotientEquiv v.asIdeal I e rfl).trans (Ideal.quotEquivOfEq hIp)).trans (Int.quotientSpanNatEquivZMod p)).toEquiv, 𝕎, ZMod.card]
  exact ⟨hn ▸ hp, hn ▸ hIp⟩

private lemma γ₆ : Function.Injective (fun v : ℍ (𝓞 ℚ) ↦ v.asIdeal.absNorm) := fun u w h ↦ by
  dsimp only at h; apply HeightOneSpectrum.ext
  simpa [Ideal.map_map] using congrArg (Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom) (((γ₅ u).2.trans (by rw [h])).trans (γ₅ w).2.symm)
end

open scoped Classical

section
variable {F : Type*} [Field F]

private lemma σ₁ [Fintype F] (hp : (Fintype.card F).Prime) : CharP F (Fintype.card F) := by
  have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (1 : F)))
  simp only [nsmul_eq_mul, mul_one] at h
  exact ringChar.of_eq ((hp.eq_one_or_self_of_dvd _ (ringChar.dvd h)).resolve_left CharP.ringChar_ne_one)

private lemma σ₂ (x : F) : ∀ m (Q : F[X]), ((𝔻 (R := F))^[m] ((X - C x) ^ m * Q)).eval x = (m.factorial : F) * Q.eval x
  | 0, _ => by simp
  | m + 1, Q => by
    rw [Function.iterate_succ_apply, show 𝔻 ((X - C x) ^ (m + 1) * Q) =
      (X - C x) ^ m * (C ((m + 1 : ℕ) : F) * Q + (X - C x) * 𝔻 Q) by
      rw [𝔻, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]; ring,
      σ₂ x m]; simp [Nat.factorial_succ]; ring

private lemma σ₃ {p : ℕ} [CharP F p] (hp : p.Prime) {Φ : F[X]} (hΦ : Φ ≠ 0) {x : F} {K : ℕ}
    (hK : K ≤ p) (hd : ∀ k < K, ((𝔻 (R := F))^[k] Φ).eval x = 0) : K ≤ Φ.rootMultiplicity x := by
  by_contra h; push Not at h; set m := Φ.rootMultiplicity x
  obtain ⟨Q, hQ, hn⟩ := Φ.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hΦ x
  have hz := hd m h; rw [hQ, σ₂] at hz
  exact mul_ne_zero (by rw [ne_eq, CharP.cast_eq_zero_iff F p, hp.dvd_factorial]; omega) (fun h0 ↦ hn (dvd_iff_isRoot.mpr h0)) hz

private def σ₄ (g : F[X]) (c : F) : F[X] →ₗ[F] F[X] where
  toFun q := g * 𝔻 q - C c * 𝔻 g * q
  map_add' _ _ := by simp only [map_add]; ring
  map_smul' _ _ := by simp only [Polynomial.smul_eq_C_mul, 𝔻, derivative_mul, derivative_C, zero_mul, RingHom.id_apply]; ring

private lemma σ₅ {g : F[X]} (hg : g.natDegree = 3) (c : F) {q : F[X]} {N : ℕ} (hN : 1 ≤ N) (hq : q.natDegree < N) :
    (σ₄ g c q).natDegree < N + 2 := by
  have h1 : (g * 𝔻 q).natDegree < N + 2 := by
    by_cases h0 : q.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h0, 𝔻, derivative_C, mul_zero, natDegree_zero]; omega
    · have := natDegree_derivative_lt h0; dsimp only [𝔻]; exact natDegree_mul_le.trans_lt (by omega)
  have h2 : (C c * 𝔻 g * q).natDegree < N + 2 := by
    have := (natDegree_C_mul_le c _).trans (natDegree_derivative_le g); dsimp only [𝔻]; exact natDegree_mul_le.trans_lt (by omega)
  exact (natDegree_sub_le _ _).trans_lt (max_lt h1 h2)

private def σ₆ (g : F[X]) (δ : F) : ℕ → (F[X] →ₗ[F] F[X])
  | 0 => LinearMap.id
  | k + 1 => (σ₄ g ((k : F) + δ)).comp (σ₆ g δ k)

private lemma σ₇ {g : F[X]} (hg : g.natDegree = 3) (δ : F) {q : F[X]} {M : ℕ} (hM : 1 ≤ M) (hq : q.natDegree < M) :
    ∀ k, (σ₆ g δ k q).natDegree < M + 2 * k
  | 0 => hq
  | k + 1 => by
    change (σ₄ g ((k : F) + δ) (σ₆ g δ k q)).natDegree < M + 2 * (k + 1)
    exact (σ₅ hg _ (by omega) (σ₇ hg δ hM hq k)).trans_eq (by omega)

private def σ₈ (M : ℕ) : (Fin M → F) →ₗ[F] F[X] where
  toFun c := ∑ i : Fin M, C (c i) * X ^ i.1
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, 𝕌]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_sum, Polynomial.smul_eq_C_mul]
    exact sum_congr rfl fun _ _ ↦ by ring

private lemma σ₉ {M : ℕ} (c : Fin M → F) (j : ℕ) : (σ₈ M c).coeff j = if h : j < M then c ⟨j, h⟩ else 0 := by
  simp only [σ₈, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [sum_eq_single ⟨j, h⟩]
    · simp
    · exact fun b _ hb ↦ by simp [show j ≠ b.1 from fun e ↦ hb (Fin.ext e.symm)]
    · exact fun h' ↦ absurd (mem_univ _) h'
  · exact sum_eq_zero fun b _ ↦ by simp [show j ≠ b.1 by omega]

private lemma σ₀ {M : ℕ} (hM : 1 ≤ M) (c : Fin M → F) : (σ₈ M c).natDegree < M := by
  by_cases h0 : σ₈ M c = 0
  · rw [h0, natDegree_zero]; exact hM
  · by_contra h; push Not at h
    have l := leadingCoeff_ne_zero.mpr h0; rw [leadingCoeff, σ₉, dif_neg (by omega)] at l; exact l rfl

private lemma τ₁ [Fintype F] (hp : (Fintype.card F).Prime) (h1 : 100 ≤ Fintype.card F) {g : F[X]} (hg : g.natDegree = 3) :
    ((univ.filter fun x : F ↦ (g.eval x) ^ (Fintype.card F / 2) = 1).card : ℝ) ≤ (Fintype.card F : ℝ) / 2 + 16 * sqrt (Fintype.card F) := by
  set p := Fintype.card F; have : CharP F p := σ₁ hp
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2 : (2 : F) ≠ 0 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)); omega
  set M := (p - 3) / 2; set L := Nat.sqrt p; set K := 2 * L - 15
  have hLg : 10 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hLs : L ^ 2 ≤ p := by rw [sq]; exact Nat.sqrt_le p
  have hLl : p < (L + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt p
  have h2M : 2 * M + 3 = p := by omega
  have hKe : K + 15 = 2 * L := by omega
  have hKp : K ≤ p := by nlinarith
  let U := σ₆ g 0; let Z := σ₆ g (2 : F)⁻¹
  let V := (Fin L → Fin M → F) × (Fin L → Fin M → F)
  let W := (k : Fin K) → Fin (M + L + 2 * k.1) → F
  let P (k : Fin K) : V →ₗ[F] F[X] := ∑ l : Fin L, (LinearMap.mulRight F (X ^ l.1 : F[X])).comp
    ((U k.1).comp ((σ₈ M).comp ((LinearMap.proj l).comp (LinearMap.fst F _ _))) +
     (Z k.1).comp ((σ₈ M).comp ((LinearMap.proj l).comp (LinearMap.snd F _ _))))
  let Ψ : V →ₗ[F] W := LinearMap.pi fun k ↦ LinearMap.pi fun j ↦ (lcoeff F j.1).comp (P k)
  have hlt : Module.finrank F W < Module.finrank F V := by
    have hV : Module.finrank F V = 2 * L * M := by simp [V, Module.finrank_prod, Module.finrank_pi_fintype]; ring
    have hW : Module.finrank F W = ∑ k : Fin K, (M + L + 2 * k.1) := by simp [W, Module.finrank_pi_fintype]
    have hs : ∑ k : Fin K, (M + L + 2 * k.1) = K * (M + L) + K * (K - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ M + L + 2 * k)]; simp only [𝕌, sum_const, card_range, smul_eq_mul]
      rw [← mul_sum, mul_comm 2, sum_range_id_mul_two]; ring
    have : K - 1 ≤ K := Nat.sub_le _ _; rw [hV, hW, hs]; nlinarith
  obtain ⟨⟨v, hΨ⟩, hvn⟩ : ∃ x : LinearMap.ker Ψ, x ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank F (LinearMap.ker Ψ) by
      have := LinearMap.finrank_range_add_finrank_ker Ψ
      have : Module.finrank F (LinearMap.range Ψ) ≤ Module.finrank F W := Submodule.finrank_le _; omega)
  let a l := σ₈ M (v.1 l); let b l := σ₈ M (v.2 l); let y : F[X] := g ^ (p / 2)
  have ha l : (a l).natDegree < M := σ₀ (by omega) _
  have hb l : (b l).natDegree < M := σ₀ (by omega) _
  let Φ : F[X] := ∑ l : Fin L, (a l + b l * y) * X ^ (p * l.1)
  have hyn : y ≠ 0 := pow_ne_zero _ (fun h ↦ by simp [h] at hg)
  have hyd : y.natDegree = p + M := by rw [natDegree_pow, hg]; omega
  have hΦn : Φ ≠ 0 := by
    let tm : Fin L ⊕ Fin L → F[X] | Sum.inl l => a l * X ^ (p * l.1) | Sum.inr l => b l * y * X ^ (p * l.1)
    let idf : Fin L ⊕ Fin L → ℕ × Bool | Sum.inl l => (l.1, false) | Sum.inr l => (l.1 + 1, true)
    have hfi : Function.Injective idf := fun s t e ↦ by cases s <;> cases t <;> simp [idf, Fin.ext_iff] at e ⊢; exact e; omega
    have hdg : ∀ t, tm t ≠ 0 → ((tm t).natDegree / p, decide (M ≤ (tm t).natDegree % p)) = idf t := fun t ht ↦ by
      cases t with
      | inl l =>
        have hp0 := left_ne_zero_of_mul ht; have := ha l
        rw [show (tm (Sum.inl l)).natDegree = (a l).natDegree + p * l.1 by simp only [tm, natDegree_mul hp0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow],
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [idf, show ¬ M ≤ (a l).natDegree by omega]
      | inr l =>
        have hp0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht); have := hb l
        rw [show (tm (Sum.inr l)).natDegree = (b l).natDegree + M + p * (l.1 + 1) by
          simp only [tm, natDegree_mul (mul_ne_zero hp0 hyn) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 hyn, hyd, natDegree_X_pow]; ring,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [idf]
    let T := univ.filter fun t : Fin L ⊕ Fin L ↦ tm t ≠ 0
    have hTn : T.Nonempty := by
      by_contra hT; rw [not_nonempty_iff_eq_empty] at hT
      have h0 : ∀ t, tm t = 0 := fun t ↦ by_contra fun h ↦ eq_empty_iff_forall_notMem.mp hT t (mem_filter.mpr ⟨mem_univ _, h⟩)
      apply hvn (Subtype.ext ?_); ext l i
      · simpa [a, σ₉, i.2] using congrArg (fun q : F[X] ↦ q.coeff i.1) ((mul_eq_zero.mp (h0 (Sum.inl l))).resolve_right (pow_ne_zero _ X_ne_zero))
      · simpa [b, σ₉, i.2] using congrArg (fun q : F[X] ↦ q.coeff i.1) ((mul_eq_zero.mp ((mul_eq_zero.mp (h0 (Sum.inr l))).resolve_right (pow_ne_zero _ X_ne_zero))).resolve_right hyn)
    obtain ⟨t₀, ht₀, hmx⟩ := exists_max_image T (fun t ↦ (tm t).natDegree) hTn
    intro h0; have hc := congrArg (fun q : F[X] ↦ q.coeff (tm t₀).natDegree) h0
    rw [coeff_zero, show Φ = ∑ t, tm t by rw [Fintype.sum_sum_type]; simp only [Φ, tm, add_mul, 𝕌],
      ← sum_filter_ne_zero, finsetSum_coeff, sum_eq_single t₀] at hc
    · exact leadingCoeff_ne_zero.mpr (mem_filter.mp ht₀).2 hc
    · exact fun t ht hne ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (hmx t ht) fun e ↦ hne (hfi (by rw [← hdg t (mem_filter.mp ht).2, ← hdg t₀ (mem_filter.mp ht₀).2, e])))
    · exact fun h ↦ absurd ht₀ h
  have hΦd : Φ.natDegree ≤ p * (L + 1) := natDegree_sum_le_of_forall_le _ _ fun l _ ↦ by
    have := ha l; have := hb l
    have h3 : (b l * y).natDegree ≤ M + (p + M) := natDegree_mul_le.trans (by omega)
    have : p * l.1 + p ≤ p * L := by rw [← mul_add_one]; exact Nat.mul_le_mul_left p l.2
    have := (natDegree_mul_le (p := a l + b l * y) (q := X ^ (p * l.1))).trans (add_le_add (natDegree_add_le _ _) (natDegree_X_pow_le _))
    have : p * (L + 1) = p * L + p := by ring
    have := max_le (by omega : (a l).natDegree ≤ M + (p + M)) h3; omega
  have hdy : g * 𝔻 y = -(C (2 : F)⁻¹ * 𝔻 g * y) := by
    have hh : ((p / 2 : ℕ) : F) = -(2 : F)⁻¹ := eq_neg_of_add_eq_zero_left <| by
      have h1' : (2 : F) * ((p / 2 : ℕ) : F) + 1 = 0 := by
        rw [show (2 : F) * ((p / 2 : ℕ) : F) + 1 = ((2 * (p / 2) + 1 : ℕ) : F) by push_cast; ring,
          show 2 * (p / 2) + 1 = p by omega]; exact CharP.cast_eq_zero F p
      calc ((p / 2 : ℕ) : F) + (2 : F)⁻¹ = (2 : F)⁻¹ * ((2 : F) * ((p / 2 : ℕ) : F) + 1) := by field_simp
        _ = 0 := by rw [h1', mul_zero]
    calc g * 𝔻 y = C ((p / 2 : ℕ) : F) * 𝔻 g * (g ^ (p / 2 - 1) * g) := by simp only [y, 𝔻, derivative_pow]; ring
      _ = C ((p / 2 : ℕ) : F) * 𝔻 g * y := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = -(C (2 : F)⁻¹ * 𝔻 g * y) := by rw [hh, map_neg]; ring
  have hdX : ∀ l : Fin L, 𝔻 (X ^ (p * l.1) : F[X]) = 0 := fun l ↦ by
    rw [𝔻, derivative_X_pow, show ((p * l.1 : ℕ) : F) = 0 by rw [Nat.cast_mul, CharP.cast_eq_zero F p, zero_mul], _root_.map_zero, zero_mul]
  have hdi : ∀ k, g ^ k * (𝔻 (R := F))^[k] Φ = ∑ l : Fin L, (U k (a l) + Z k (b l) * y) * X ^ (p * l.1) := fun k ↦ by
    induction k with
    | zero => simp [U, Z, σ₆, Φ]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hl : g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) = C (k : F) * 𝔻 g * (g ^ k * (𝔻 (R := F))^[k] Φ) + g ^ (k + 1) * 𝔻 ((𝔻 (R := F))^[k] Φ) := by
        rw [𝔻, derivative_mul, derivative_pow]; cases k with | zero => simp | succ k' => simp only [Nat.add_sub_cancel]; rw [pow_succ g (k' + 1), pow_succ g k']; ring
      have hr : g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) =
          ∑ l : Fin L, (g * 𝔻 (U k (a l)) + (g * 𝔻 (Z k (b l)) - C (2 : F)⁻¹ * 𝔻 g * Z k (b l)) * y) * X ^ (p * l.1) := by
        rw [ih, map_sum, mul_sum]; refine sum_congr rfl fun l _ ↦ ?_
        rw [𝔻, derivative_mul, hdX l, mul_zero, add_zero, derivative_add, derivative_mul]
        linear_combination Z k (b l) * X ^ (p * l.1) * hdy
      rw [show g ^ (k + 1) * 𝔻 ((𝔻 (R := F))^[k] Φ) = g * 𝔻 (g ^ k * (𝔻 (R := F))^[k] Φ) - C (k : F) * 𝔻 g * (g ^ k * (𝔻 (R := F))^[k] Φ) by linear_combination -hl,
        hr, ih, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      simp only [U, Z, σ₆, LinearMap.comp_apply, σ₄, LinearMap.coe_mk, AddHom.coe_mk, add_zero, map_add]; ring
  have hPk : ∀ k : Fin K, ∑ l : Fin L, (U k.1 (a l) + Z k.1 (b l)) * X ^ l.1 = 0 := fun k ↦ by
    ext j; rw [coeff_zero]
    by_cases hj : j < M + L + 2 * k.1
    · have h0 : (P k v).coeff j = 0 := congrFun (congrFun hΨ k) ⟨j, hj⟩
      simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.proj_apply] at h0; exact h0
    · refine coeff_eq_zero_of_natDegree_lt ((natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_).trans_lt (by omega : M + L + 2 * k.1 - 1 < j))
      have : (U k.1 (a l) + Z k.1 (b l)).natDegree < M + 2 * k.1 :=
        (natDegree_add_le _ _).trans_lt (max_lt (σ₇ hg 0 (by omega) (ha l) k.1) (σ₇ hg (2 : F)⁻¹ (by omega) (hb l) k.1))
      exact natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := F) l.1; omega)
  let S := univ.filter fun x : F ↦ (g.eval x) ^ (p / 2) = 1
  have hKS : K * S.card ≤ p * (L + 1) := calc
    K * S.card = ∑ _x ∈ S, K := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, Φ.rootMultiplicity x := sum_le_sum fun x hx ↦ by
        have xg : (g.eval x) ^ (p / 2) = 1 := (mem_filter.mp hx).2
        refine σ₃ hp hΦn hKp fun k hk ↦ ?_
        have ev := congrArg (eval x) (hdi k); simp only [eval_mul, eval_pow, eval_finsetSum, eval_add, eval_X, y] at ev
        have hP := congrArg (eval x) (hPk ⟨k, hk⟩); simp only [eval_finsetSum, eval_mul, eval_add, eval_pow, eval_X, eval_zero] at hP
        have h0 : ∑ l : Fin L, ((U k (a l)).eval x + (Z k (b l)).eval x * (g.eval x) ^ (p / 2)) * x ^ (p * l.1) = 0 :=
          (sum_congr rfl fun l _ ↦ by rw [xg, mul_one, pow_mul, FiniteField.pow_card]).trans hP
        rw [h0] at ev
        exact (mul_eq_zero.mp ev).resolve_left (pow_ne_zero k fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow (by omega : p / 2 ≠ 0)] at xg))
    _ = ∑ x ∈ S, Φ.roots.count x := by simp only [Polynomial.count_roots]
    _ ≤ Φ.roots.card := by
        rw [← Multiset.toFinset_sum_count_eq Φ.roots]
        exact ((sum_subset inter_subset_left fun x hx hn ↦ Multiset.count_eq_zero.mpr fun h ↦ hn (mem_inter.mpr ⟨hx, Multiset.mem_toFinset.mpr h⟩)).symm).trans_le
          (sum_le_sum_of_subset inter_subset_right)
    _ ≤ Φ.natDegree := card_roots' Φ
    _ ≤ p * (L + 1) := hΦd
  have hS : S.card ≤ p := (card_le_univ S).trans (by simp [p])
  have h2L : (2 : ℝ) * L * S.card ≤ p * L + 16 * p := by
    have : 2 * L * S.card = K * S.card + 15 * S.card := by rw [← add_mul, hKe]
    have : 2 * L * S.card ≤ p * L + 16 * p := by nlinarith
    exact_mod_cast this
  have hsq : sqrt (p : ℝ) ≤ (L : ℝ) + 1 := sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hLl.le⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hsp : (sqrt p) ^ 2 = p := sq_sqrt (by positivity)
  have hsn : 0 ≤ sqrt p := sqrt_nonneg _
  change (S.card : ℝ) ≤ _; nlinarith

private lemma τ₂ [Fintype F] (hp : (Fintype.card F).Prime) (h1 : 100 ≤ Fintype.card F) (W : Γ F) [W.IsElliptic] :
    |((Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) : ℝ)| ≤ 33 * sqrt (Fintype.card F) := by
  set p := Fintype.card F; have : CharP F p := σ₁ hp
  have rc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  have h2 : (2 : F) ≠ 0 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)); omega
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  let g : F[X] := X ^ 3 + C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 + C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)
  have gd : g.natDegree = 3 := by unfold g; compute_degree!
  have gn : g ≠ 0 := fun h ↦ by simp [h] at gd
  let u x := g.eval x
  have hc : ∀ x y : F, (y + (W.a₁ * x + W.a₃) / 2) ^ 2 - u x = y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := fun x y ↦ by
    simp only [u, g, eval_add, eval_mul, eval_pow, eval_X, eval_C]; field_simp; ring
  have hpt : Nat.card W.Point = Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} + 1 := by
    have e1 : W.Point ≃ Option {xy : F × F // W.Equation xy.1 xy.2} := W.pointEquiv
    let e2 : {xy : F × F // W.Equation xy.1 xy.2} ≃ {xy : F × F // xy.2 ^ 2 = u xy.1} := {
      toFun := fun ⟨(x, y), h⟩ ↦ ⟨(x, y + (W.a₁ * x + W.a₃) / 2), by rw [W.equation_iff] at h; linear_combination hc x y + h⟩
      invFun := fun ⟨(x, y), h⟩ ↦ ⟨(x, y - (W.a₁ * x + W.a₃) / 2), by
        rw [W.equation_iff]; have h1' := hc x (y - (W.a₁ * x + W.a₃) / 2)
        rw [show y - (W.a₁ * x + W.a₃) / 2 + (W.a₁ * x + W.a₃) / 2 = y by ring] at h1'; linear_combination h - h1'⟩
      left_inv := fun ⟨(x, y), _⟩ ↦ Subtype.ext (Prod.ext rfl (by ring))
      right_inv := fun ⟨(x, y), _⟩ ↦ Subtype.ext (Prod.ext rfl (by ring)) }
    rw [𝕆 e1, Finite.card_option, 𝕆 e2]
  let Sp := univ.filter fun x : F ↦ (u x) ^ (p / 2) = 1
  let Sn := univ.filter fun x : F ↦ (u x) ^ (p / 2) = -1
  let Sz := univ.filter fun x : F ↦ u x = 0
  have hf : ∀ x : F, Nat.card {y : F // y ^ 2 = u x} = if u x = 0 then 1 else if (u x) ^ (p / 2) = 1 then 2 else 0 := fun x ↦ by
    split_ifs with x0 x1
    · rw [x0]; exact (𝕆 { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨0, by simp⟩, left_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (sq_eq_zero_iff.mp hy).symm, right_inv := fun _ ↦ rfl : _ ≃ Unit }).trans (by simp)
    · obtain ⟨r, hr⟩ := (FiniteField.isSquare_iff rc x0).mpr x1
      have rn : r ≠ -r := fun h ↦ by rcases mul_eq_zero.mp (by linear_combination h : (2 : F) * r = 0) with h' | rfl; exact h2 h'; simp at hr; exact x0 hr
      let e : {y : F // y ^ 2 = u x} ≃ Bool := {
        toFun := fun ⟨y, _⟩ ↦ decide (y = r)
        invFun := fun b ↦ if b then ⟨r, by rw [hr, sq]⟩ else ⟨-r, by rw [neg_sq, hr, sq]⟩
        left_inv := fun ⟨y, hy⟩ ↦ by rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hy, hr, sq] : y ^ 2 = r ^ 2) with rfl | rfl <;> simp [rn.symm]
        right_inv := fun b ↦ by cases b <;> simp [rn.symm] }
      rw [𝕆 e]; simp
    · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨y, hy⟩ ↦ x1 ((FiniteField.isSquare_iff rc x0).mp ⟨y, by rw [← hy, sq]⟩)⟩)
  have sg : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} = ∑ x : F, Nat.card {y : F // y ^ 2 = u x} := by
    let e : {xy : F × F // xy.2 ^ 2 = u xy.1} ≃ Σ x : F, {y : F // y ^ 2 = u x} :=
      { toFun := fun ⟨(x, y), h⟩ ↦ ⟨x, y, h⟩, invFun := fun ⟨x, y, h⟩ ↦ ⟨(x, y), h⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [𝕆 e, Nat.card_sigma]
  have c1 : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} = 2 * Sp.card + Sz.card := by
    rw [sg]; simp_rw [hf]
    have hs : ∀ x : F, (if u x = 0 then 1 else if (u x) ^ (p / 2) = 1 then 2 else 0) = (if (u x) ^ (p / 2) = 1 then 2 else 0) + (if u x = 0 then 1 else 0) := fun x ↦ by
      by_cases x0 : u x = 0
      · rw [x0, if_pos rfl, zero_pow (by omega), if_neg zero_ne_one, if_pos rfl, zero_add]
      · rw [if_neg x0, if_neg x0, add_zero]
    simp_rw [hs]; rw [𝕌]; simp only [sum_ite, sum_const, smul_eq_mul, mul_one]
    change Sp.card * 2 + 0 + (Sz.card + 0) = _; omega
  have c2 : Nat.card {xy : F × F // xy.2 ^ 2 = u xy.1} + 2 * Sn.card + Sz.card = 2 * p := by
    have hs : (∑ x : F, Nat.card {y : F // y ^ 2 = u x}) + (∑ x : F, if (u x) ^ (p / 2) = -1 then 2 else 0) +
        (∑ x : F, if u x = 0 then 1 else 0) = ∑ _x : F, 2 := by
      rw [← 𝕌, ← 𝕌]; refine sum_congr rfl fun x _ ↦ ?_; rw [hf]
      by_cases x0 : u x = 0
      · rw [x0, zero_pow (by omega), if_pos rfl, if_neg (by simp : (0 : F) ≠ -1), if_pos rfl]
      · rcases FiniteField.pow_dichotomy rc x0 with h | h
        · change (if u x = 0 then 1 else if (u x) ^ (Fintype.card F / 2) = 1 then 2 else 0) + (if (u x) ^ (Fintype.card F / 2) = -1 then 2 else 0) + (if u x = 0 then 1 else 0) = 2
          rw [if_neg x0, h, if_pos rfl, if_neg (fun h' ↦ h2 (by linear_combination h')), if_neg x0]
        · change (if u x = 0 then 1 else if (u x) ^ (Fintype.card F / 2) = 1 then 2 else 0) + (if (u x) ^ (Fintype.card F / 2) = -1 then 2 else 0) + (if u x = 0 then 1 else 0) = 2
          rw [if_neg x0, h, if_neg (fun h' ↦ h2 (by linear_combination -h')), if_pos rfl, if_neg x0]
    rw [← sg] at hs; simp only [sum_ite, sum_const, card_univ, smul_eq_mul, mul_one] at hs
    change _ + (Sn.card * 2 + 0) + (Sz.card + 0) = p * 2 at hs; omega
  have hSz : Sz.card ≤ 3 := (card_le_card fun x hx ↦ Multiset.mem_toFinset.mpr ((mem_roots gn).mpr (mem_filter.mp hx).2)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans gd.le))
  have hSp : (Sp.card : ℝ) ≤ (p : ℝ) / 2 + 16 * sqrt p := τ₁ hp h1 gd
  have hSn : (Sn.card : ℝ) ≤ (p : ℝ) / 2 + 16 * sqrt p := by
    obtain ⟨c, cn⟩ := FiniteField.exists_nonsquare rc
    have c0 : c ≠ 0 := by rintro rfl; exact cn ⟨0, by simp⟩
    have cp : c ^ (p / 2) = -1 := (FiniteField.pow_dichotomy rc c0).resolve_left fun h ↦ cn ((FiniteField.isSquare_iff rc c0).mpr h)
    rw [show Sn = univ.filter fun x : F ↦ ((C c * g).eval x) ^ (p / 2) = 1 by
      ext x; simp only [Sn, u, mem_filter, mem_univ, true_and, eval_mul, eval_C, mul_pow, cp]
      exact ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linear_combination -h⟩]
    exact τ₁ hp h1 (by rw [natDegree_C_mul c0, gd])
  have : (10 : ℝ) ≤ sqrt p := le_sqrt (by norm_num) (by positivity) |>.mpr (by exact_mod_cast h1)
  have : (Nat.card W.Point : ℝ) = 2 * Sp.card + Sz.card + 1 := by exact_mod_cast (by omega : Nat.card W.Point = 2 * Sp.card + Sz.card + 1)
  have : (Nat.card W.Point : ℝ) + 2 * Sn.card + Sz.card = 2 * p + 1 := by exact_mod_cast (by omega : Nat.card W.Point + 2 * Sn.card + Sz.card = 2 * p + 1)
  have : (Sz.card : ℝ) ≤ 3 := by exact_mod_cast hSz
  rw [abs_le]; push_cast; constructor <;> linarith

private lemma τ₃ [Finite F] (W : Γ F) : 1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  let _ := Fintype.ofFinite F
  let enc : W.Point → Option {xy : F × F // W.Equation xy.1 xy.2} | .zero => none | .some x y h => some ⟨(x, y), h.1⟩
  have hi : Function.Injective enc := fun P Q h ↦ by cases P <;> cases Q <;> simp_all [enc]
  have : Finite W.Point := Finite.of_injective enc hi
  refine ⟨Nat.card_pos, ?_⟩
  calc Nat.card W.Point ≤ Nat.card (Option {xy : F × F // W.Equation xy.1 xy.2}) := Nat.card_le_card_of_injective enc hi
    _ = (∑ x : F, Nat.card {y : F // W.Equation x y}) + 1 := by
        rw [Finite.card_option, 𝕆 { toFun := fun xy ↦ ⟨xy.1.1, xy.1.2, xy.2⟩, invFun := fun xy ↦ ⟨(xy.1, xy.2.1), xy.2.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl : _ ≃ Σ x : F, {y : F // W.Equation x y} }, Nat.card_sigma]
    _ ≤ (∑ _x : F, 2) + 1 := by
        gcongr with x
        let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
        have qd : q.natDegree = 2 := by unfold q; compute_degree!
        have qn : q ≠ 0 := fun h ↦ by simp [h] at qd
        have hs : Nat.card {y : F // W.Equation x y} ≤ q.roots.toFinset.card := by
          rw [𝕎, ← card_univ, ← card_image_of_injective _ Subtype.val_injective]
          exact card_le_card fun y hy ↦ by
            obtain ⟨⟨y, h'⟩, _, rfl⟩ := mem_image.mp hy
            rw [Multiset.mem_toFinset, mem_roots qn, IsRoot.def]; rw [W.equation_iff] at h'
            simp only [q, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]; linear_combination h'
        exact hs.trans ((Multiset.toFinset_card_le _).trans ((card_roots' q).trans qd.le))
    _ = 2 * Nat.card F + 1 := by simp [mul_comm]

end

private def ω₁ (t : ℝ) (f : ArithmeticFunction ℤ) (n : ℕ) : ℝ := |(f n : ℝ)| / (n : ℝ) ^ t
private def ω₂ (t : ℝ) (f : ArithmeticFunction ℤ) (B : ℝ) : Prop := ∀ S : Finset ℕ, ∑ n ∈ S, ω₁ t f n ≤ B

private lemma ω₃ (t : ℝ) : ω₂ t 1 1 := fun S ↦ by
  have he (n : ℕ) : ω₁ t 1 n = if n = 1 then 1 else 0 := by by_cases h : n = 1 <;> simp [ω₁, h]
  simp_rw [he]; simp; split <;> norm_num

private lemma ω₄ {t B D : ℝ} {f g : ArithmeticFunction ℤ} (hf : ω₂ t f B) (hg : ω₂ t g D) : ω₂ t (f * g) (B * D) := fun S ↦ by
  let H (p : ℕ × ℕ) := ω₁ t f p.1 * ω₁ t g p.2; let P := S.biUnion Nat.divisorsAntidiagonal
  calc _ ≤ ∑ n ∈ S, ∑ p ∈ n.divisorsAntidiagonal, H p := sum_le_sum fun n _ ↦ by
        unfold ω₁; rw [ArithmeticFunction.mul_apply, Int.cast_sum]
        refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
        rw [sum_div]; exact sum_congr rfl fun p hp ↦ by
          rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, mul_rpow (by positivity) (by positivity), Int.cast_mul, abs_mul]; unfold H ω₁; ring
    _ = ∑ p ∈ P, H p := (sum_biUnion fun _ _ _ _ h ↦ disjoint_left.mpr fun _ hi hj ↦ h ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hj).1)).symm
    _ ≤ ∑ p ∈ (P.image Prod.fst) ×ˢ (P.image Prod.snd), H p :=
        𝕊 (fun _ hp ↦ mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩) fun _ _ _ ↦ mul_nonneg (by unfold ω₁; positivity) (by unfold ω₁; positivity)
    _ = (∑ i ∈ P.image Prod.fst, ω₁ t f i) * ∑ j ∈ P.image Prod.snd, ω₁ t g j := by rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (hf _) (hg _) (sum_nonneg fun _ _ ↦ by unfold ω₁; positivity) (by simpa using hf ∅)

private lemma ω₅ (G : PowerSeries ℤ) (a b : ℤ) (q : ℕ) (hq : 1 < q) (t : ℝ)
    (hG : G * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1)
    (hu : |(a : ℝ)| * (q : ℝ) ^ (-t) + |(b : ℝ)| * ((q : ℝ) ^ (-t)) ^ 2 < 1) :
    ω₂ t (𝕁 q G) (1 - (|(a : ℝ)| * (q : ℝ) ^ (-t) + |(b : ℝ)| * ((q : ℝ) ^ (-t)) ^ 2))⁻¹ := by
  rw [show ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one]] at hG
  have c0 : G.coeff 0 = 1 := by simpa using congrArg (PowerSeries.coeff 0) hG
  have c1 : G.coeff 1 = a := by
    have h := congrArg (PowerSeries.coeff 1) hG
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, pow_two, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, mul_zero] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, c0] at h
    simp only [one_ne_zero, ↓reduceIte, one_mul, add_zero] at h; linarith
  have c2 : ∀ m, G.coeff (m + 2) = a * G.coeff (m + 1) - b * G.coeff m := fun m ↦ by
    have h := congrArg (PowerSeries.coeff (m + 2)) hG
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, pow_two] at h
    rw [if_neg (by omega)] at h; linarith
  set r : ℝ := (q : ℝ) ^ (-t); set A : ℝ := |(a : ℝ)|; set B : ℝ := |(b : ℝ)|
  let f m : ℝ := |(G.coeff m : ℝ)| * r ^ m
  have f0 : f 0 = 1 := by simp [f, c0]
  have f1 : f 1 = A * r := by simp [f, c1, A]
  have f2 : ∀ m, f (m + 2) ≤ A * r * f (m + 1) + B * r ^ 2 * f m := fun m ↦ by
    have : |(G.coeff (m + 2) : ℝ)| ≤ A * |(G.coeff (m + 1) : ℝ)| + B * |(G.coeff m : ℝ)| := by
      rw [c2 m]; push_cast; exact (abs_sub _ _).trans (by simp only [abs_mul]; rfl)
    calc f (m + 2) ≤ (A * |(G.coeff (m + 1) : ℝ)| + B * |(G.coeff m : ℝ)|) * r ^ (m + 2) := by dsimp [f]; gcongr
      _ = A * r * f (m + 1) + B * r ^ 2 * f m := by dsimp [f]; ring
  have hN : ∀ N, ∑ m ∈ range (N + 1), f m ≤ (1 - (A * r + B * r ^ 2))⁻¹ := fun N ↦ by
    set S := ∑ m ∈ range (N + 1), f m
    have hl : S ≤ 1 + (A * r + B * r ^ 2) * S := by
      cases N with
      | zero =>
        rw [show S = 1 by simp [S, f0]]
        have : 0 ≤ A * r + B * r ^ 2 := by positivity
        linarith
      | succ N' =>
        have h1 : S = 1 + A * r * f 0 + ∑ m ∈ range N', f (m + 2) := by simp only [S, sum_range_succ', f0, f1]; ring
        have h2 : f 0 + ∑ m ∈ range N', f (m + 1) ≤ S := by
          rw [show f 0 + ∑ m ∈ range N', f (m + 1) = ∑ m ∈ range (N' + 1), f m by rw [sum_range_succ', add_comm]]
          exact 𝕊 (range_mono (by omega)) fun _ _ _ ↦ by positivity
        have h3 : ∑ m ∈ range N', f m ≤ S := 𝕊 (range_mono (by omega)) fun _ _ _ ↦ by positivity
        calc S ≤ 1 + A * r * f 0 + ∑ m ∈ range N', (A * r * f (m + 1) + B * r ^ 2 * f m) := by rw [h1]; gcongr with m; exact f2 m
          _ = 1 + A * r * (f 0 + ∑ m ∈ range N', f (m + 1)) + B * r ^ 2 * ∑ m ∈ range N', f m := by rw [𝕌, ← mul_sum, ← mul_sum]; ring
          _ ≤ 1 + (A * r + B * r ^ 2) * S := by nlinarith [show 0 ≤ A * r by positivity, show 0 ≤ B * r ^ 2 by positivity]
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hu)]; linarith
  intro S; let N := S.sup id; let T := S.filter fun n ↦ n ∈ Set.range (q ^ ·)
  calc ∑ n ∈ S, ω₁ t (𝕁 q G) n
      = ∑ n ∈ T, ω₁ t (𝕁 q G) n := (sum_subset (filter_subset _ _) fun n hn hnot ↦ by
          simp [ω₁, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ fun h ↦ hnot (mem_filter.mpr ⟨hn, h⟩)]).symm
    _ ≤ ∑ n ∈ (range (N + 1)).image (q ^ ·), ω₁ t (𝕁 q G) n :=
        𝕊 (fun n hn ↦ by
          obtain ⟨hnS, m, rfl⟩ := mem_filter.mp hn
          have := (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq m)).le
          have : q ^ m ≤ N := le_sup (f := id) hnS
          exact mem_image.mpr ⟨m, mem_range.mpr (by omega), rfl⟩) fun _ _ _ ↦ by unfold ω₁; positivity
    _ = ∑ m ∈ range (N + 1), f m := by
        rw [sum_image fun _ _ _ _ h ↦ Nat.pow_right_injective hq h]
        refine sum_congr rfl fun m _ ↦ ?_
        simp only [ω₁, ofPowerSeries_apply_pow hq, Nat.cast_pow, f, r, div_eq_mul_inv]
        congr 1; rw [← rpow_neg (by positivity), ← rpow_natCast, ← rpow_mul (by positivity), mul_comm, rpow_mul (by positivity), rpow_natCast]
    _ ≤ _ := hN N

private lemma ω₆ (E : WeierstrassCurve ℚ) (v : ℍ (𝓞 ℚ)) {t : ℝ} (ht : 3 / 2 < t) :
    ω₂ t ((E.baseChange (α₀ v)).localEulerFactor (ι₀ v))
      (1 + max 68 (24 * (100 : ℝ) ^ (t - 1 / 2)) * ((v.asIdeal.absNorm : ℝ) ^ (t - 1 / 2))⁻¹) := by
  set q := v.asIdeal.absNorm; set M := max 68 (24 * (100 : ℝ) ^ (t - 1 / 2))
  let R := ι₀ v; let W := E.baseChange (α₀ v); let k := Δ R
  have : Finite k := Finite.of_equiv _ (γ₃ (K := ℚ) v).toEquiv; let _ := Fintype.ofFinite k
  have hc : Nat.card k = q := γ₄ v; have hp : q.Prime := (γ₅ v).1
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hqp : (0 : ℝ) < q := by linarith
  have hpf : ∃ a b : ℤ, W.localPolynomial R = 1 - C a * X + C b * X ^ 2 ∧
      |(a : ℝ)| ≤ (q : ℝ) ∧ |(b : ℝ)| ≤ (q : ℝ) ∧ (100 ≤ q → |(a : ℝ)| ≤ 33 * sqrt q) := by
    by_cases hg : (W.minimal R).HasGoodReduction R
    · let E' := (W.minimal R).reduction R
      have : E'.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
      refine ⟨(Nat.card k : ℤ) + 1 - Nat.card E'.toAffine.Point, Nat.card k, by simp only [localPolynomial, hg, ↓reduceIte]; rfl, ?_, by rw [hc]; simp [abs_of_nonneg hqp.le], ?_⟩
      · have ⟨lo, hi⟩ := τ₃ E'.toAffine; rw [hc, abs_le]; push_cast
        have : (1 : ℝ) ≤ Nat.card E'.toAffine.Point := by exact_mod_cast lo
        have : (Nat.card E'.toAffine.Point : ℝ) ≤ 2 * q + 1 := by rw [← hc]; exact_mod_cast hi
        constructor <;> linarith
      · intro h1; have fc : Fintype.card k = q := by rw [← 𝕎, hc]
        have hf := τ₂ (fc.symm ▸ hp) (fc.symm ▸ h1) E'.toAffine; rw [fc] at hf; rw [hc]; push_cast; exact hf
    · have hb : ∃ a : ℤ, |(a : ℝ)| ≤ 1 ∧ W.localPolynomial R = 1 - C a * X + C 0 * X ^ 2 := by
        simp only [localPolynomial, hg, ↓reduceIte]; split_ifs
        · exact ⟨1, by simp, by simp⟩
        · exact ⟨-1, by simp, by simp⟩
        · exact ⟨0, by simp, by simp⟩
      obtain ⟨a, ha1, hP⟩ := hb
      have : (1 : ℝ) ≤ sqrt q := le_sqrt (by norm_num) hqp.le |>.mpr (by linarith)
      exact ⟨a, 0, hP, ha1.trans (by linarith), by simp [hqp.le], fun _ ↦ by linarith⟩
  obtain ⟨a, b, hP, hat, hba, ha1⟩ := hpf
  have hGm : W.localPowerSeries R * ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ) = 1 :=
    hP ▸ PowerSeries.invOfUnit_mul _ _ (by rw [hP]; simp)
  set r : ℝ := (q : ℝ) ^ (-t); set u : ℝ := |(a : ℝ)| * r + |(b : ℝ)| * r ^ 2; set w : ℝ := ((q : ℝ) ^ (t - 1 / 2))⁻¹
  have hr1 : (q : ℝ) * r = (q : ℝ) ^ (1 - t) := by dsimp [r]; rw [← rpow_one_add' hqp.le (by linarith)]; ring_nf
  have hr2 : (q : ℝ) * r ^ 2 = (q : ℝ) ^ (1 - 2 * t) := by dsimp [r]; rw [← rpow_natCast, ← rpow_mul hqp.le, ← rpow_one_add' hqp.le (by push_cast; linarith)]; ring_nf
  have hul : u < 24 / 25 := by
    have h1 := (𝔼 (by linarith : (1 : ℝ) ≤ q) (by linarith : 1 - t ≤ -(1 / 2 : ℝ))).trans (rpow_le_rpow_of_nonpos (by norm_num) hq2 (by norm_num))
    have h2 : (q : ℝ) ^ (1 - 2 * t) ≤ 1 / 4 := ((𝔼 (by linarith : (1 : ℝ) ≤ q) (by linarith : 1 - 2 * t ≤ -(2 : ℝ))).trans (rpow_le_rpow_of_nonpos (by norm_num) hq2 (by norm_num))).trans (by norm_num)
    have hs : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 71 / 100 := by
      rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, inv_lt_comm₀ (by positivity) (by norm_num), lt_sqrt (by norm_num)]; norm_num
    have : u ≤ (q : ℝ) ^ (1 - t) + (q : ℝ) ^ (1 - 2 * t) := by rw [← hr1, ← hr2]; dsimp [u]; gcongr
    linarith
  have hl := ω₅ (W.localPowerSeries R) a b q hp.one_lt t hGm (by linarith)
  change ω₂ t (𝕁 (Nat.card k) (W.localPowerSeries R)) _; rw [hc]; intro S; refine (hl S).trans ?_; have : 0 ≤ w := by positivity
  by_cases h1 : 100 ≤ q
  · have we : sqrt q * r = w := by dsimp [r, w]; rw [sqrt_eq_rpow, ← rpow_add hqp, ← rpow_neg hqp.le]; congr 1; ring
    have : |(a : ℝ)| * r ≤ 33 * w := (mul_le_mul_of_nonneg_right (ha1 h1) (by positivity)).trans_eq (by rw [mul_assoc, we])
    have : |(b : ℝ)| * r ^ 2 ≤ w := (mul_le_mul_of_nonneg_right hba (by positivity)).trans
      (hr2.trans_le ((𝔼 (by linarith) (by linarith : 1 - 2 * t ≤ -(t - 1 / 2))).trans_eq (rpow_neg hqp.le _)))
    have : w ≤ 1 / 100 := by
      simpa [w, one_div] using inv_anti₀ (by norm_num) ((by exact_mod_cast h1 : (100 : ℝ) ≤ q).trans ((rpow_one _).symm.trans_le (𝔼 (by linarith) (by linarith))))
    have : (1 - u)⁻¹ ≤ 1 + 68 * w := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have : (1 - 34 * w) * (1 + 68 * w) ≤ (1 - u) * (1 + 68 * w) := by gcongr; linarith
      nlinarith
    have : 68 ≤ M := le_max_left _ _; nlinarith
  · have : (1 - u)⁻¹ ≤ 25 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have wg : ((100 : ℝ) ^ (t - 1 / 2))⁻¹ ≤ w := inv_anti₀ (by positivity) (rpow_le_rpow hqp.le (by exact_mod_cast (by omega : q ≤ 100)) (by linarith))
    have : 24 ≤ M * w := (show (24 : ℝ) = (24 * (100 : ℝ) ^ (t - 1 / 2)) * ((100 : ℝ) ^ (t - 1 / 2))⁻¹ by field_simp).trans_le
      (mul_le_mul (le_max_right _ _) wg (by positivity) (by positivity))
    linarith

private theorem summable_LSeries :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ),
      3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s := by
  intro E _ s hs
  let t := s.re; let q (v : ℍ (𝓞 ℚ)) := v.asIdeal.absNorm; let M := max 68 (24 * (100 : ℝ) ^ (t - 1 / 2))
  let F (v : ℍ (𝓞 ℚ)) := (E.baseChange (α₀ v)).localEulerFactor (ι₀ v)
  let b (v : ℍ (𝓞 ℚ)) := M * ((q v : ℝ) ^ (t - 1 / 2))⁻¹
  have hb (v) : 0 ≤ b v := by dsimp [b, M]; positivity
  have sb : Summable b := ((summable_nat_rpow_inv.mpr (by linarith : 1 < t - 1 / 2)).comp_injective γ₆).mul_left M
  have : Northcott q := ⟨fun n ↦ (Set.finite_le_nat n).preimage γ₆.injOn⟩
  have st : ∀ n, ∀ᶠ T : Finset (ℍ (𝓞 ℚ)) in atTop, (∏ v ∈ T, F v) n = E.LFunction n := by
    have e : F = fun v ↦ 𝕁 (q v) ((E.baseChange (α₀ v)).localPowerSeries (ι₀ v)) := by ext v n; simp only [F, localEulerFactor, γ₄, q]
    change ∀ n, ∀ᶠ T in atTop, (∏ v ∈ T, F v) n = eulerProduct F n
    rw [e]; exact tendsTo_eulerProduct_ofPowerSeries q _ fun _ ↦ by simp [localPowerSeries]
  have pr (T : Finset (ℍ (𝓞 ℚ))) : ω₂ t (∏ v ∈ T, F v) (∏ v ∈ T, (1 + b v)) := by
    induction T using Finset.induction_on with
    | empty => simpa using ω₃ t
    | insert v T hv ih => rw [prod_insert hv, prod_insert hv]; exact ω₄ (ω₆ E v hs) ih
  have gl : ω₂ t E.LFunction (exp (∑' v, b v)) := fun S ↦ by
    obtain ⟨T, hT⟩ := (S.eventually_all.mpr fun n _ ↦ st n).exists
    calc ∑ n ∈ S, ω₁ t E.LFunction n = ∑ n ∈ S, ω₁ t (∏ v ∈ T, F v) n := sum_congr rfl fun n hn ↦ by simp only [ω₁, hT n hn]
      _ ≤ ∏ v ∈ T, (1 + b v) := pr T S
      _ ≤ exp (∑ v ∈ T, b v) := prod_one_add_le_exp_sum T hb
      _ ≤ exp (∑' v, b v) := exp_le_exp.mpr (sb.sum_le_tsum T fun v _ ↦ hb v)
  refine summable_norm_iff.mp ((summable_of_sum_le (fun _ ↦ by unfold ω₁; positivity) gl).congr fun n ↦ ?_)
  rw [LSeries.norm_term_eq]; by_cases h : n = 0 <;> simp [ω₁, h, Complex.norm_intCast, t]

end

end OMA_WEAKBSD_LS

namespace CMContinuation

open Filter
open scoped Topology MatrixGroups

private lemma exists_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      C • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let r₁ : ℚ := -W.b₂ / 12
  let s₁ : ℚ := -W.a₁ / 2
  let t₁ : ℚ := -(W.a₃ + r₁ * W.a₁) / 2
  let C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha1 : W₁.a₁ = 0 := by
    change (C₁ • W).a₁ = 0
    simp only [WeierstrassCurve.variableChange_a₁, C₁, s₁, inv_one, Units.val_one]
    ring
  have ha2 : W₁.a₂ = 0 := by
    change (C₁ • W).a₂ = 0
    simp only [WeierstrassCurve.variableChange_a₂, C₁, r₁, s₁, WeierstrassCurve.b₂,
      inv_one, Units.val_one]
    ring
  have ha3 : W₁.a₃ = 0 := by
    change (C₁ • W).a₃ = 0
    simp only [WeierstrassCurve.variableChange_a₃, C₁, r₁, t₁, inv_one, Units.val_one]
    ring
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₁.a₄.pos W₁.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C₂.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    simp [C₂, u]
  let A : ℤ := (d : ℤ) ^ 3 * (W₁.a₄.num * (W₁.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W₁.a₆.num * (W₁.a₄.den : ℤ))
  have hA : (d : ℚ) ^ 4 * W₁.a₄ = (A : ℚ) := by
    have h4 : (W₁.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₄.pos.ne'
    have hrat : W₁.a₄ = (W₁.a₄.num : ℚ) / (W₁.a₄.den : ℚ) := (Rat.num_div_den W₁.a₄).symm
    rw [hrat]
    simp only [A, d]
    push_cast
    field_simp [h4]
  have hB : (d : ℚ) ^ 6 * W₁.a₆ = (B : ℚ) := by
    have h6 : (W₁.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₆.pos.ne'
    have hrat : W₁.a₆ = (W₁.a₆.num : ℚ) / (W₁.a₆.den : ℚ) := (Rat.num_div_den W₁.a₆).symm
    rw [hrat]
    simp only [B, d]
    push_cast
    field_simp [h6]
  have heq : (C₂ * C₁) • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
    rw [mul_smul]
    change C₂ • W₁ = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ext
    · simp [WeierstrassCurve.variableChange_a₁, C₂, ha1]
    · simp [WeierstrassCurve.variableChange_a₂, C₂, ha1, ha2]
    · simp [WeierstrassCurve.variableChange_a₃, C₂, ha1, ha3]
    · simp only [WeierstrassCurve.variableChange_a₄, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hA
    · simp only [WeierstrassCurve.variableChange_a₆, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hB
  have hΔ : ((C₂ * C₁) • W).Δ ≠ 0 := ((C₂ * C₁) • W).isUnit_Δ.ne_zero
  have hΔ_eq : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ)).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [heq, hΔ_eq] at hΔ
  have hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hzero
    apply hΔ
    have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C₂ * C₁, A, B, hAB, heq⟩

private lemma eq_of_multiplicative_of_prime_pow {c g : ℕ → ℂ}
    (hc1 : c 1 = 1) (hg1 : g 1 = 1)
    (hcmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hgmul : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n)
    (hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → c (p ^ k) = g (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → c n = g n := by
  intro n hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => simpa using hc1.trans hg1.symm
    | succ k => exact hpow p hp (k + 1) (Nat.succ_pos k)
  | coprime a b ha hb hcop iha ihb =>
    rw [hcmul a b hcop, hgmul a b hcop, iha (by omega), ihb (by omega)]

/-- (1) For a group of width one at `∞`, the Hecke L-function of a weight-two cusp form is the
Dirichlet series of any sequence that agrees with its `q`-expansion coefficients for `n ≥ 1`,
on the half-plane `Re s > 2` where the modular series converges. -/
private theorem hecke_eq_dirichlet_of_two_lt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n)
    {s : ℂ} (hs : 2 < s.re) :
    ModularForm.L (two_pos : (0 : ℤ) < 2) f s = LSeries c s := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [hw] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term c s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
  rw [← he] at h
  exact h.tsum_eq.symm

/-- (2) An entire function that equals a Dirichlet series on `Re s > 2` equals it on
`Re s > 3/2` as soon as the series converges absolutely there. -/
private theorem eq_LSeries_of_summable {c : ℕ → ℂ}
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable c s) {M : ℂ → ℂ}
    (hM : Differentiable ℂ M) (h : ∀ s : ℂ, 2 < s.re → M s = LSeries c s)
    {s : ℂ} (hs : 3 / 2 < s.re) : M s = LSeries c s := by
  have habs : LSeries.abscissaOfAbsConv c ≤ ((3 / 2 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      hsum y (by simpa using hy)
  have hc : AnalyticOnNhd ℂ (LSeries c) {z : ℂ | 3 / 2 < z.re} :=
    (LSeries_analyticOnNhd c).mono fun z hz ↦
      lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hz)
  have hev : M =ᶠ[nhds (3 : ℂ)] LSeries c := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
    exact h z hz
  have hMa : AnalyticOnNhd ℂ M {z : ℂ | 3 / 2 < z.re} := fun z _ ↦ hM.analyticAt z
  exact hMa.eqOn_of_preconnected_of_eventuallyEq hc (convex_halfSpace_re_gt _).isPreconnected
    (show (3 / 2 : ℝ) < (3 : ℂ).re by norm_num) hev hs

open WeierstrassCurve

/-- On a short model the exceptional invariants force the linear or constant term to vanish. -/
private lemma exceptional_coefficients (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (A B : ℤ)
    (hmodel : C • E = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩)
    (hj : E.j = 0 ∨ E.j = 1728) : A = 0 ∨ B = 0 := by
  rw [← variableChange_j E C] at hj
  rcases hj with hj | hj
  · have h := (C • E).j_eq_zero_iff.mp hj
    rw [hmodel] at h
    left
    simpa [c₄, b₂, b₄] using h
  · have hmul : (C • E).Δ * (C • E).j = (C • E).c₄ ^ 3 := by
      rw [j, ← mul_assoc, ← coe_Δ', Units.mul_inv, one_mul]
    rw [hj, mul_comm, c_relation] at hmul
    have h : (C • E).c₆ = 0 := by
      apply sq_eq_zero_iff.mp
      exact sub_eq_self.mp hmul
    rw [hmodel] at h
    right
    simpa [c₆, b₂, b₆] using h

/-- Transfer prime-power agreement on the short model to all positive indices of E. -/
private lemma modularity (h1 : H1) (h2 : H2) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hj : E.j = 0 ∨ E.j = 1728) :
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  obtain ⟨C, A, B, hAB, hmodel⟩ := exists_short_integral_model E
  let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hmod :
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (W.LFunction (p ^ k) : ℂ)) := by
    rcases exceptional_coefficients E C A B hmodel hj with hA | hB
    · subst A
      have hB : B ≠ 0 := by
        rintro rfl
        exact hAB (by norm_num)
      simpa only [W, Int.cast_zero] using h1 B hB
    · subst B
      have hA : A ≠ 0 := by
        rintro rfl
        exact hAB (by norm_num)
      simpa only [W, Int.cast_zero] using h2 A hA
  obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := hmod
  refine ⟨N, hN, f, ?_⟩
  have hL : W.LFunction = E.LFunction := by
    rw [show W = C • E from hmodel.symm, CMModel.LFunction_change]
  rw [hL] at hfpow
  have hEmul := OMAHecke.isMultiplicative_LFunction E
  exact eq_of_multiplicative_of_prime_pow hf1 (by exact_mod_cast hEmul.map_one) hfmul
    (fun m n hmn ↦ by exact_mod_cast hEmul.map_mul_of_coprime hmn) hfpow

end CMContinuation

open CMContinuation Filter
open scoped Topology

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H1_R1.H1 := by
  intro h1 h2 E _ hj
  obtain ⟨N, hN, f, hc⟩ := modularity h1 h2 E hj
  have : NeZero N := ⟨hN.ne'⟩
  let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hdiff : Differentiable ℂ F := CuspForm.differentiable_L _ f
  have hsum := OMA_WEAKBSD_LS.summable_LSeries E
  have hF : HasseWeil.HasAnalyticContinuation E F := by
    refine ⟨fun z ↦ hdiff.analyticAt z, ?_⟩
    intro z hz
    exact eq_LSeries_of_summable hsum hdiff
      (fun w hw ↦ hecke_eq_dirichlet_of_two_lt
        (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hc hw) hz
  have hagree : F =ᶠ[𝓝 4] LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ)) := by
    filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num : (3 / 2 : ℝ) < (4 : ℂ).re)] with s hs
    exact hF.2 s hs
  exact ⟨F, hF, OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.central_derivative_diagonal
    hdiff hagree (hsum 3 (by norm_num))⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R3_H1_R1_H1_R1
