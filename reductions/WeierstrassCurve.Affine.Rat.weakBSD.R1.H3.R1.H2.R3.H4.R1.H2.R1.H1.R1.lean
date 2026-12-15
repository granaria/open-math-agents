import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4.R1.H2.R1.H1
-- Credit: @granaria

/-!
Splits modularity for rational elliptic curves with `j ∈ {0, 1728}` into the two distinct
complex-multiplication short integral prime-power families:

* `H1` (`j = 0`, CM by `ℤ[ζ₃]`): short integral curves `y² = x³ + B` (`B : ℤ, B ≠ 0`);
* `H2` (`j = 1728`, CM by `ℤ[i]`): short integral curves `y² = x³ + A x` (`A : ℤ, A ≠ 0`).

In `main` we prove unconditionally:
1. Every elliptic curve `E` over `ℚ` admits an admissible `VariableChange ℚ` to a short integral
   model `⟨0, 0, 0, A, B⟩` with `4 A³ + 27 B² ≠ 0` (reused from `R1.H3.R1.H2.R2`).
2. `j = 0` forces `A = 0, B ≠ 0`, and `j = 1728` forces `B = 0, A ≠ 0`.
3. `WeierstrassCurve.LFunction` is invariant under admissible `VariableChange ℚ` (reused from
   `proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean`) and is multiplicative,
   lifting prime-power agreement of multiplicative `q`-expansions to all `n ≥ 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R1_H1_R1

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain.HeightOneSpectrum

/-- Prime-power modularity for the `j = 0` CM family `y² = x³ + B` (`B ≠ 0`, CM by `ℤ[ζ₃]`). -/
def H1 : Prop :=
  ∀ (B : ℤ), B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for the `j = 1728` CM family `y² = x³ + A x` (`A ≠ 0`, CM by `ℤ[i]`). -/
def H2 : Prop :=
  ∀ (A : ℤ), A ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

section Helpers

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
private lemma point_card_change {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let e : F × F ≃ F × F := {
    toFun p := (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := Prod.ext (by simp) (by simp; field_simp; ring)
    right_inv p := by ext <;> (simp; field_simp; ring) }
  have hns (p : F × F) :
      (C • W).toAffine.Nonsingular p.1 p.2 ↔ W.toAffine.Nonsingular (e p).1 (e p).2 := by
    have h : (⟨1, p.1, 0, p.2⟩ : VariableChange F) * C =
        ⟨C.u, 0, C.s, 0⟩ * ⟨1, (e p).1, 0, (e p).2⟩ := by
      ext <;> simp [e, VariableChange.mul_def] <;> ring
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← mul_smul, h, mul_smul]
    simp [variableChange_a₆]
  exact Nat.card_congr <| (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv hns).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
private lemma nodePoly_splits_iff {F : Type*} [Field F] (W : WeierstrassCurve F)
    (V : VariableChange F) :
    (C (V • W).c₄ * X ^ 2 + C ((V • W).a₁ * (V • W).c₄) * X -
        C (54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄)).Splits ↔
      (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F)
      (h : (C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
        C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)).Splits) :
      (C (C' • U).c₄ * X ^ 2 + C ((C' • U).a₁ * (C' • U).c₄) * X -
        C (54 * (C' • U).b₆ - 3 * (C' • U).b₂ * (C' • U).b₄ + (C' • U).a₂ * (C' • U).c₄)).Splits := by
    have hq (a b c u s v : F) :
        C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
        C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
          C (v * (c - a * s ^ 2 - b * s)) := by
      simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
        map_sub, map_pow, map_ofNat]
      ring
    have heq :
        C (C' • U).c₄ * X ^ 2 + C ((C' • U).a₁ * (C' • U).c₄) * X -
          C (54 * (C' • U).b₆ - 3 * (C' • U).b₂ * (C' • U).b₄ + (C' • U).a₂ * (C' • U).c₄) =
        C ((C'.u : F)⁻¹) ^ 6 *
          (C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
            C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)).comp (C (C'.u : F) * X + C C'.s) := by
      rw [← map_pow, hq]
      simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
        variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
      congr 3 <;> congr 1 <;> (field_simp <;> unfold WeierstrassCurve.c₄ <;> ring)
    rw [heq]
    exact ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one (by compute_degree))
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
private lemma localPolynomial_change (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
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
      le_of_not_gt fun h ↦
        (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := A))).2 h inferInstance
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
    simpa [v, Units.val_inv_eq_inv_val] using
      (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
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
    have hmap (A : WeierstrassCurve R) :
        (C A.c₄ * X ^ 2 + C (A.a₁ * A.c₄) * X -
            C (54 * A.b₆ - 3 * A.b₂ * A.b₄ + A.a₂ * A.c₄)).map (residue R) =
          C (A.map (residue R)).c₄ * X ^ 2 + C ((A.map (residue R)).a₁ * (A.map (residue R)).c₄) * X -
            C (54 * (A.map (residue R)).b₆ - 3 * (A.map (residue R)).b₂ * (A.map (residue R)).b₄ +
              (A.map (residue R)).a₂ * (A.map (residue R)).c₄) := by
      simp [map_ofNat]
    change ((C VI.c₄ * X ^ 2 + C (VI.a₁ * VI.c₄) * X -
        C (54 * VI.b₆ - 3 * VI.b₂ * VI.b₄ + VI.a₂ * VI.c₄)).map (residue R)).Splits ↔
      ((C UI.c₄ * X ^ 2 + C (UI.a₁ * UI.c₄) * X -
        C (54 * UI.b₆ - 3 * UI.b₂ * UI.b₄ + UI.a₂ * UI.c₄)).map (residue R)).Splits
    rw [hmap, hmap]
    change (C (V.reduction R).c₄ * X ^ 2 + C ((V.reduction R).a₁ * (V.reduction R).c₄) * X -
        C (54 * (V.reduction R).b₆ - 3 * (V.reduction R).b₂ * (V.reduction R).b₄ +
          (V.reduction R).a₂ * (V.reduction R).c₄)).Splits ↔
      (C (U.reduction R).c₄ * X ^ 2 + C ((U.reduction R).a₁ * (U.reduction R).c₄) * X -
        C (54 * (U.reduction R).b₆ - 3 * (U.reduction R).b₂ * (U.reduction R).b₄ +
          (U.reduction R).a₂ * (U.reduction R).c₄)).Splits
    exact hred ▸ nodePoly_splits_iff (U.reduction R) (C'.map (residue R))
  unfold localPolynomial
  simp only [show (J • W).minimal R = V from rfl, show W.minimal R = U from rfl, hgood, hsplit, hmult]
  split_ifs with hg
  · have : (U.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [hred, point_card_change]
  all_goals rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
private lemma LFunction_variableChange (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) : (C • E).LFunction = E.LFunction := by
  refine congrArg ArithmeticFunction.eulerProduct (funext fun p ↦ ?_)
  have : (E.baseChange (p.adicCompletion ℚ)).IsElliptic := by unfold baseChange; infer_instance
  change ((C • E).map (algebraMap ℚ (p.adicCompletion ℚ))).localEulerFactor
    (p.adicCompletionIntegers ℚ) = _
  rw [← map_variableChange]
  simp only [localEulerFactor, localPowerSeries, localPolynomial_change]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean (via LTS Wiki)
private lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean (via LTS Wiki)
private lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean (via LTS Wiki)
private lemma isMultiplicative_localEulerFactor {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have h1 : (W.localPowerSeries R).constantCoeff = 1 := localPowerSeries_constantCoeff W
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hcard : Nat.card (IsLocalRing.ResidueField R) = Fintype.card (IsLocalRing.ResidueField R) :=
      Nat.card_eq_fintype_card
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [hcard]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ h1
  · have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := by
      have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
      exact Nat.card_eq_zero_of_infinite
    rw [hzero]
    have hfun : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, h1]
    rw [hfun]
    exact ArithmeticFunction.isMultiplicative_one

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean (via LTS Wiki)
private lemma isMultiplicative_LFunction (W : WeierstrassCurve ℚ) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
    isMultiplicative_localEulerFactor _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.lean (via LTS Wiki)
private lemma exists_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      C • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let r₁ : ℚ := -W.b₂ / 12
  let s₁ : ℚ := -W.a₁ / 2
  let t₁ : ℚ := -(W.a₃ + r₁ * W.a₁) / 2
  let C₁ : VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha1 : W₁.a₁ = 0 := by
    change (C₁ • W).a₁ = 0
    simp only [variableChange_a₁, C₁, s₁, inv_one, Units.val_one]
    ring
  have ha2 : W₁.a₂ = 0 := by
    change (C₁ • W).a₂ = 0
    simp only [variableChange_a₂, C₁, r₁, s₁, b₂, inv_one, Units.val_one]
    ring
  have ha3 : W₁.a₃ = 0 := by
    change (C₁ • W).a₃ = 0
    simp only [variableChange_a₃, C₁, r₁, t₁, inv_one, Units.val_one]
    ring
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₁.a₄.pos W₁.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C₂ : VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C₂.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by simp [C₂, u]
  let A : ℤ := (d : ℤ) ^ 3 * (W₁.a₄.num * (W₁.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W₁.a₆.num * (W₁.a₄.den : ℤ))
  have hA : (d : ℚ) ^ 4 * W₁.a₄ = (A : ℚ) := by
    have h4 : (W₁.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₄.pos.ne'
    have hrat : W₁.a₄ = (W₁.a₄.num : ℚ) / (W₁.a₄.den : ℚ) := (Rat.num_div_den W₁.a₄).symm
    rw [hrat]; simp only [A, d]; push_cast; field_simp [h4]
  have hB : (d : ℚ) ^ 6 * W₁.a₆ = (B : ℚ) := by
    have h6 : (W₁.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₆.pos.ne'
    have hrat : W₁.a₆ = (W₁.a₆.num : ℚ) / (W₁.a₆.den : ℚ) := (Rat.num_div_den W₁.a₆).symm
    rw [hrat]; simp only [B, d]; push_cast; field_simp [h6]
  have heq : (C₂ * C₁) • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
    rw [mul_smul]
    change C₂ • W₁ = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ext
    · simp [variableChange_a₁, C₂, ha1]
    · simp [variableChange_a₂, C₂, ha1, ha2]
    · simp [variableChange_a₃, C₂, ha1, ha3]
    · simp only [variableChange_a₄, hu_inv, C₂, ha1, ha2, ha3]; simpa using hA
    · simp only [variableChange_a₆, hu_inv, C₂, ha1, ha2, ha3]; simpa using hB
  have hΔ : ((C₂ * C₁) • W).Δ ≠ 0 := ((C₂ * C₁) • W).isUnit_Δ.ne_zero
  have hΔ_eq : (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [Δ, b₂, b₄, b₆, b₈]; ring
  rw [heq, hΔ_eq] at hΔ
  have hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hzero; apply hΔ
    have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C₂ * C₁, A, B, hAB, heq⟩

private lemma short_j_eq_zero {A B : ℤ} (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (hW : W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩)
    (hj : W.j = 0) : A = 0 ∧ B ≠ 0 := by
  have hc4 : W.c₄ = 0 := (j_eq_zero_iff (W := W)).mp hj
  have hc4' : W.c₄ = -48 * (A : ℚ) := by
    rw [hW]; simp [c₄, b₂, b₄]; ring
  rw [hc4'] at hc4
  have hAQ : (A : ℚ) = 0 := by linarith
  have hA : A = 0 := Int.cast_eq_zero.mp hAQ
  refine ⟨hA, ?_⟩
  intro hB
  exact hAB (by simp [hA, hB])

private lemma short_j_eq_1728 {A B : ℤ} (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (hW : W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩)
    (hj : W.j = 1728) : B = 0 ∧ A ≠ 0 := by
  have hmul : W.c₄ ^ 3 = 1728 * W.Δ := by
    have hj' : ((W.Δ'⁻¹ : ℚˣ) : ℚ) * W.c₄ ^ 3 = 1728 := hj
    have hΔu : (W.Δ' : ℚ) = W.Δ := rfl
    have h1 := congrArg (fun x : ℚ ↦ (W.Δ' : ℚ) * x) hj'
    rw [← mul_assoc, Units.mul_inv, one_mul, hΔu, mul_comm] at h1
    exact h1
  have hc4' : W.c₄ = -48 * (A : ℚ) := by
    rw [hW]; simp [c₄, b₂, b₄]; ring
  have hΔ' : W.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    rw [hW]; simp [Δ, b₂, b₄, b₆, b₈]; ring
  rw [hc4', hΔ'] at hmul
  have hBsq : (B : ℚ) ^ 2 = 0 := by linarith
  have hBQ : (B : ℚ) = 0 := sq_eq_zero_iff.mp hBsq
  have hB : B = 0 := Int.cast_eq_zero.mp hBQ
  refine ⟨hB, ?_⟩
  intro hA
  exact hAB (by simp [hA, hB])

end Helpers

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R1.H1 := by
  intro h1 h2 E hE hj
  obtain ⟨C, A, B, hAB, hmodel⟩ := exists_short_integral_model (E : WeierstrassCurve ℚ)
  have hjC : (C • (E : WeierstrassCurve ℚ)).j = E.j := variableChange_j (E : WeierstrassCurve ℚ) C
  have hL : (C • (E : WeierstrassCurve ℚ)).LFunction = (E : WeierstrassCurve ℚ).LFunction :=
    LFunction_variableChange (E : WeierstrassCurve ℚ) C
  have hEmul : (E : WeierstrassCurve ℚ).LFunction.IsMultiplicative :=
    isMultiplicative_LFunction (E : WeierstrassCurve ℚ)
  rcases hj with hj0 | hj1728
  · obtain ⟨rfl, hB⟩ := short_j_eq_zero hAB (C • (E : WeierstrassCurve ℚ)) hmodel (hjC.trans hj0)
    obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := h1 B hB
    have hEeq : (C • (E : WeierstrassCurve ℚ)) = ⟨0, 0, 0, 0, (B : ℚ)⟩ := by simpa using hmodel
    refine ⟨N, hN, f, eq_of_multiplicative_of_prime_pow hf1 (by exact_mod_cast hEmul.map_one) hfmul
      (fun m n hmn ↦ by exact_mod_cast hEmul.map_mul_of_coprime hmn) (fun p hp k hk ↦ ?_)⟩
    have hpk := hfpow p hp k hk
    change (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) =
      ((⟨0, 0, 0, 0, (B : ℚ)⟩ : WeierstrassCurve ℚ).LFunction (p ^ k) : ℂ) at hpk
    rw [hpk, ← hEeq]
    exact congrArg (fun g : ArithmeticFunction ℤ ↦ (g (p ^ k) : ℂ)) hL
  · obtain ⟨rfl, hA⟩ := short_j_eq_1728 hAB (C • (E : WeierstrassCurve ℚ)) hmodel (hjC.trans hj1728)
    obtain ⟨N, hN, f, hf1, hfmul, hfpow⟩ := h2 A hA
    have hEeq : (C • (E : WeierstrassCurve ℚ)) = ⟨0, 0, 0, (A : ℚ), 0⟩ := by simpa using hmodel
    refine ⟨N, hN, f, eq_of_multiplicative_of_prime_pow hf1 (by exact_mod_cast hEmul.map_one) hfmul
      (fun m n hmn ↦ by exact_mod_cast hEmul.map_mul_of_coprime hmn) (fun p hp k hk ↦ ?_)⟩
    have hpk := hfpow p hp k hk
    change (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) =
      ((⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ).LFunction (p ^ k) : ℂ) at hpk
    rw [hpk, ← hEeq]
    exact congrArg (fun g : ArithmeticFunction ℤ ↦ (g (p ^ k) : ℂ)) hL

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H2_R1_H1_R1
