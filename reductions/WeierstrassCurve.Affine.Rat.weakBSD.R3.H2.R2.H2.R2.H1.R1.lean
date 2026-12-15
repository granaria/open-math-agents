import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H1
-- Credit: @granaria

/-!
Reduces Coates--Wiles for congruent-number twists `v • (y² = x³ - n² x)` (`Squarefree n`,
`meromorphicOrderAt L 1 = 0 → ∀ P, IsOfFinAddOrder P`) to three independent theorems:

* `H1`: Entire analytic continuation `M` of `E_n.LSeries` from `{Re s > 2}` for every squarefree `n`,
  together with central vanishing `M 1 = 0` for the negative-sign residue classes `n % 8 ∈ {5, 6, 7}`.
* `H2`: Even positive-sign Coates--Wiles (`n % 8 = 2`, dyadic conductor exponent 4 over `ℚ(i)`),
  excluding the elementary descent cases `n = 2` and `n = 2p` (`p ≡ 5 mod 8`).
* `H3`: Odd positive-sign Coates--Wiles (`n > 2`, `n % 8 ∈ {1, 3}`, not prime `n ≡ 3 mod 8`,
  dyadic conductor exponent 3 over `ℚ(i)`).

In `main`, we prove unconditionally:
1. `LFunction_variableChange`: invariance of `WeierstrassCurve.LFunction` (and `LSeries`) under
   admissible `VariableChange ℚ`.
2. `geometric_variableChange_equiv`: point-group isomorphism `(v • E).toAffine.Point ≃+ E.toAffine.Point`,
   transporting `IsOfFinAddOrder`.
3. `modular_ne_zero_of_order_zero`: transferring `meromorphicOrderAt L 1 = 0` from any meromorphic
   continuation `L` on `Re s > 3/2` to `M 1 ≠ 0` for any entire continuation `M` agreeing on `Re s > 2`.
4. Classical Fermat infinite descent closing `n ∈ {1, 2}`, prime `n ≡ 3 (mod 8)`, and `n = 2p`
   (`p ≡ 5 mod 8`), reused from `proofs/CongruentNumber.Tunnell_odd.R1.H2.R1.H3.lean`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2_H1_R1

open WeierstrassCurve

/-- Entire analytic continuation of `E_n.LSeries` for all squarefree `n`, with central vanishing
for the negative root-number classes `n % 8 ∈ {5, 6, 7}`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Squarefree n →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    ∃ M : ℂ → ℂ,
      Differentiable ℂ M ∧
      (∀ s : ℂ, 2 < s.re → M s = E.LSeries s) ∧
      (5 ≤ n % 8 → M 1 = 0)

/-- Even positive-sign Coates--Wiles (`n % 8 = 2`, dyadic conductor exponent 4 over `ℚ(i)`),
outside the elementary descent cases `n = 2` and `n = 2p` (`p ≡ 5 mod 8`). -/
def H2 : Prop :=
  ∀ (n : ℕ), Squarefree n → n % 8 = 2 →
    ¬ (n = 2 ∨ ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ n = 2 * p) →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    ∀ M : ℂ → ℂ,
      Differentiable ℂ M →
      (∀ s : ℂ, 2 < s.re → M s = E.LSeries s) →
      M 1 ≠ 0 →
      ∀ P : E.toAffine.Point, IsOfFinAddOrder P

/-- Odd positive-sign Coates--Wiles (`n > 2`, `n % 8 ∈ {1, 3}`, not prime `n ≡ 3 mod 8`,
dyadic conductor exponent 3 over `ℚ(i)`). -/
def H3 : Prop :=
  ∀ (n : ℕ), Squarefree n → 2 < n →
    (n % 8 = 1 ∨ n % 8 = 3) →
    ¬ (n.Prime ∧ n % 8 = 3) →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
    ∀ M : ℂ → ℂ,
      Differentiable ℂ M →
      (∀ s : ℂ, 2 < s.re → M s = E.LSeries s) →
      M 1 ≠ 0 →
      ∀ P : E.toAffine.Point, IsOfFinAddOrder P

section LFunctionInvariance
open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain.HeightOneSpectrum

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


end LFunctionInvariance

section PointInvariance
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.lean (via LTS Wiki)
-- Coordinate computations adapted from Michael Stoll (Apache-2.0) via the merged weakBSD.R1.H1 proof by nijv.
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

set_option maxHeartbeats 1500000 in
theorem geometric_variableChange_equiv {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (C : VariableChange F) [W.IsElliptic] :
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point,
      ∀ (x y : F) (h : (C • W).toAffine.Nonsingular x y),
      ∃ h' : W.toAffine.Nonsingular ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t),
      e (.some x y h) = .some _ _ h' := by
  have variableChange_negY (x y : F) :
      W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
    simp [negY, variableChange_a₁, variableChange_a₃]
    field


  have variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
      (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
      ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
        (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
          ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    intro ⟨hX, hY⟩
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    subst hx
    rw [variableChange_negY] at hY
    exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

  have variableChange_addX (x₁ x₂ ℓ : F) :
      W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
    simp [addX, variableChange_a₁, variableChange_a₂]
    field

  have variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
      W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
          + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
    simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
    field

  have variableChange_addY (x₁ x₂ y₁ ℓ : F) :
      W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
          + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
    simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

  have variableChange_slope {x₁ x₂ y₁ y₂ : F}
      (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
      (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
      W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
          ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
        = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rcases eq_or_ne x₁ x₂ with rfl | hx
    · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
      obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
      have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
          ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
              ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
        rw [variableChange_negY]
        exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
      rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
        ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
        div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
      simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
      field
    · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
        simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
      rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
      have h1 := sub_ne_zero.mpr hΦx
      have h2 := sub_ne_zero.mpr hx
      field


  have variableChange_equation (x y : F) :
      W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        ↔ (C • W).toAffine.Equation x y := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

  let f : (C • W).toAffine.Point → W.toAffine.Point
    | .zero => .zero
    | .some x y h => .some ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)
        (equation_iff_nonsingular.mp
          ((variableChange_equation x y).mpr (equation_iff_nonsingular.mpr h)))
  have f0 : f 0 = 0 := rfl
  have fs {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
      f (.some x y h) = .some ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)
        (equation_iff_nonsingular.mp
          ((variableChange_equation x y).mpr (equation_iff_nonsingular.mpr h))) := rfl
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have eq_some (V : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
      {h₁ : V.toAffine.Nonsingular x₁ y₁} {h₂ : V.toAffine.Nonsingular x₂ y₂} :
      (some x₁ y₁ h₁ : V.toAffine.Point) = some x₂ y₂ h₂ := by subst hx hy; rfl
  have injF : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · rw [fs h₁, fs h₂] at h
      injection h with hX hY
      have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
      exact eq_some (C • W) hx
        (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F)^2 * C.s * hx))
  have surF : Function.Surjective f := by
    rintro (_ | ⟨X,Y,h⟩)
    · exact ⟨0, f0⟩
    · let x := (X-C.r)/(C.u : F)^2
      let y := (Y-((C.u : F)^2*C.s*x+C.t))/(C.u : F)^3
      have hx : (C.u : F)^2*x+C.r = X := by dsimp [x]; field
      have hy : (C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t = Y := by dsimp only [y]; field
      have eq' : (C • W).toAffine.Equation x y := (variableChange_equation x y).mp <|
        hx ▸ hy ▸ (equation_iff_nonsingular.mpr h)
      exact ⟨.some x y (equation_iff_nonsingular.mp eq'), eq_some W hx hy⟩
  let g : (C • W).toAffine.Point →+ W.toAffine.Point := {
    toFun := f
    map_zero' := f0
    map_add' := by
      rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
      any_goals rfl
      simp only [fs]
      have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
      have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · rw [add_of_Y_eq hxy.1 hxy.2, f0]
        refine (add_of_Y_eq ?_ ?_).symm
        · rw [hxy.1]
        · rw [variableChange_negY, hxy.2, hxy.1]
      · rw [add_some hxy, add_some (variableChange_negY_ne hxy)]
        simp only [f, variableChange_slope e₁ e₂ hxy, variableChange_addX, variableChange_addY] }
  exact ⟨AddEquiv.ofBijective g ⟨injF,surF⟩, fun x y h ↦ ⟨_,fs h⟩⟩


end PointInvariance

section MeromorphicBridge
open scoped Topology

-- Source: FormalConjectures/Wikipedia/HasseWeil.lean (adapted from HasMeromorphicContinuation.unique)
private lemma modular_ne_zero_of_order_zero
    {E E' : WeierstrassCurve ℚ}
    {L M : ℂ → ℂ}
    (hseries : ∀ s : ℂ, E'.LSeries s = E.LSeries s)
    (hL : HasseWeil.HasMeromorphicContinuation E' L)
    (hord : meromorphicOrderAt L 1 = 0)
    (hM : ∀ z : ℂ, AnalyticAt ℂ M z)
    (hagree : ∀ s : ℂ, 2 < s.re → M s = E.LSeries s) :
    M 1 ≠ 0 := by
  have hMm : Meromorphic M :=
    fun z ↦ (hM z).meromorphicAt
  have h3 : meromorphicOrderAt (L - M) 3 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.2
    refine Filter.eventually_of_mem
      (nhdsWithin_le_nhds <|
        (Complex.isOpen_re_gt 2).mem_nhds
          (by norm_num : (2 : ℝ) < (3 : ℂ).re)) ?_
    intro s hs
    change (2 : ℝ) < s.re at hs
    exact sub_eq_zero.2 <|
      (hL.2 s (by linarith)).trans <|
        (hseries s).trans (hagree s hs).symm
  have h1 : meromorphicOrderAt (L - M) 1 = ⊤ := by
    exact not_not.1 fun hn ↦
      (hL.1.sub hMm).exists_meromorphicOrderAt_ne_top_iff_forall.1
        ⟨1, hn⟩ 3 h3
  have heq : L =ᶠ[𝓝[≠] (1 : ℂ)] M :=
    (meromorphicOrderAt_eq_top_iff.1 h1).mono
      fun s hs ↦ sub_eq_zero.1 hs
  have hMord : meromorphicOrderAt M 1 = 0 :=
    (meromorphicOrderAt_congr heq).symm.trans hord
  exact (hM 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
    hMord

end MeromorphicBridge

section ElementaryDescent
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/CongruentNumber.Tunnell_odd.R1.H2.R1.H3.lean (via LTS Wiki)
/-
# Elementary Fermat–Genocchi Infinite Descent for Non-Congruent Numbers

Proves `no_congruent_squares`: for `d = 1`, `d = 2`, `d = p` (prime `p ≡ 3 (mod 8)`), or
`d = 2 * p` (prime `p ≡ 5 (mod 8)`), there are no natural numbers `u, v, w, z` with `0 < w`,
`z.Coprime w`, `u ^ 2 + d * w ^ 2 = z ^ 2`, and `z ^ 2 + d * w ^ 2 = v ^ 2`.
-/

namespace FermatDescent

/- ## Section 1: Elementary Modular Arithmetic & Coprime Square-Factorization Lemmas -/

private lemma sq_mod_two (k : ℕ) : k ^ 2 % 2 = k % 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma sq_mod_four (k : ℕ) : k ^ 2 % 4 = if k % 2 = 0 then 0 else 1 := by
  set q := k / 2
  have hk : k = 2 * q + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]; simp only [↓reduceIte]
    have : k ^ 2 = 4 * q ^ 2 := by rw [hk, h]; ring
    omega
  · rw [h]; simp only [one_ne_zero, ↓reduceIte]
    have : k ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega

private lemma sq_mod_eight (k : ℕ) : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
  set q := k / 4
  have hk : k = 4 * q + k % 4 := (Nat.div_add_mod k 4).symm
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · left
    have : k ^ 2 = 8 * (2 * q ^ 2) := by rw [hk, h]; ring
    omega
  · right; left
    have : k ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega
  · right; right
    have : k ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hk, h]; ring
    omega
  · right; left
    have : k ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hk, h]; ring
    omega

private lemma odd_sq_mod_eight {k : ℕ} (hk : k % 2 = 1) : k ^ 2 % 8 = 1 := by
  have h8 := sq_mod_eight k
  have h4 := sq_mod_four k
  simp only [hk, one_ne_zero, ↓reduceIte] at h4
  omega

private lemma pow4_mod_eight (k : ℕ) : k ^ 4 % 8 = if k % 2 = 0 then 0 else 1 := by
  set q := k / 2
  have hk : k = 2 * q + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]; simp only [↓reduceIte]
    have : k ^ 4 = 8 * (2 * q ^ 4) := by rw [hk, h]; ring
    omega
  · rw [h]; simp only [one_ne_zero, ↓reduceIte]
    have : k ^ 4 = 8 * (2 * q ^ 4 + 4 * q ^ 3 + 3 * q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega

/-- If `a` and `b` are coprime and `a * b = k ^ 2`, then both `a` and `b` are squares. -/
lemma coprime_mul_eq_sq {a b k : ℕ} (hcop : a.Coprime b) (h : a * b = k ^ 2) :
    (∃ x : ℕ, a = x ^ 2) ∧ (∃ y : ℕ, b = y ^ 2) := by
  have h1 : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [hcop.gcd_eq_one]
    exact isUnit_one
  have h2 : IsUnit (gcd b a) := by
    change IsUnit (Nat.gcd b a)
    rw [hcop.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨x, hx⟩ := exists_associated_pow_of_mul_eq_pow h1 h
  obtain ⟨y, hy⟩ := exists_associated_pow_of_mul_eq_pow h2 (by rw [mul_comm]; exact h)
  rw [associated_iff_eq] at hx hy
  exact ⟨⟨x, hx.symm⟩, ⟨y, hy.symm⟩⟩

/-- If `p` is prime, `a.Coprime b`, and `a * b = p * k ^ 2`, then either `a = p * x^2, b = y^2`
or `a = x^2, b = p * y^2`. -/
lemma coprime_mul_eq_prime_mul_sq {p a b k : ℕ} (hp : p.Prime) (hcop : a.Coprime b)
    (h : a * b = p * k ^ 2) :
    (∃ x y : ℕ, a = p * x ^ 2 ∧ b = y ^ 2) ∨ (∃ x y : ℕ, a = x ^ 2 ∧ b = p * y ^ 2) := by
  have hdvd : p ∣ a * b := ⟨k ^ 2, h⟩
  rcases hp.dvd_mul.mp hdvd with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · left
    have h1 : a' * b = k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    have hcop' : a'.Coprime b := (Nat.coprime_mul_iff_left.mp hcop).2
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hcop' h1
    exact ⟨x, y, rfl, rfl⟩
  · right
    have h1 : a * b' = k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    have hcop' : a.Coprime b' := (Nat.coprime_mul_iff_right.mp hcop).2
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hcop' h1
    exact ⟨x, y, rfl, rfl⟩

/-- Four pairwise coprime numbers whose product is a square are all squares. -/
lemma four_coprime_sq {a b c d k : ℕ}
    (hab : a.Coprime b) (hac : a.Coprime c) (had : a.Coprime d)
    (hbc : b.Coprime c) (hbd : b.Coprime d) (hcd : c.Coprime d)
    (h : a * b * c * d = k ^ 2) :
    (∃ x, a = x ^ 2) ∧ (∃ y, b = y ^ 2) ∧ (∃ z, c = z ^ 2) ∧ (∃ w, d = w ^ 2) := by
  have h1 : (a * b).Coprime (c * d) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right hac had) (Nat.Coprime.mul_right hbc hbd)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coprime_mul_eq_sq h1 (by linarith)
  obtain ⟨ha, hb⟩ := coprime_mul_eq_sq hab hu
  obtain ⟨hc, hd⟩ := coprime_mul_eq_sq hcd hv
  exact ⟨ha, hb, hc, hd⟩

/-- Four pairwise coprime numbers whose product is `p * k ^ 2` (`p` prime) have exactly one
factor of the form `p * □` and the other three squares. -/
lemma four_coprime_prime_mul_sq {p a b c d k : ℕ} (hp : p.Prime)
    (hab : a.Coprime b) (hac : a.Coprime c) (had : a.Coprime d)
    (hbc : b.Coprime c) (hbd : b.Coprime d) (hcd : c.Coprime d)
    (h : a * b * c * d = p * k ^ 2) :
    (∃ x y z w, a = p * x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = p * y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = y ^ 2 ∧ c = p * z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = p * w ^ 2) := by
  have h1 : (a * b).Coprime (c * d) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right hac had) (Nat.Coprime.mul_right hbc hbd)
  rcases coprime_mul_eq_prime_mul_sq hp h1 (by linarith) with ⟨u, v, huv1, huv2⟩ | ⟨u, v, huv1, huv2⟩
  · obtain ⟨⟨z, rfl⟩, ⟨w, rfl⟩⟩ := coprime_mul_eq_sq hcd huv2
    rcases coprime_mul_eq_prime_mul_sq hp hab huv1 with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
    · exact Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩)
  · obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hab huv1
    rcases coprime_mul_eq_prime_mul_sq hp hcd huv2 with ⟨z, w, rfl, rfl⟩ | ⟨z, w, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩))

/- ## Section 2: Primitive Pythagorean Triple Parameterization over `ℕ` -/

/-- Any primitive Pythagorean triple `X^2 + Y^2 = Z^2` in `ℕ` with `0 < X, 0 < Y` admits
coprime `m > n > 0` of opposite parity such that `Z = m^2 + n^2` and
`X * Y = 2 * m * n * (m - n) * (m + n)`. -/
lemma primitive_pythagorean_nat {X Y Z : ℕ} (hcop : X.Coprime Y) (hX : 0 < X) (hY : 0 < Y)
    (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ m.Coprime n ∧ (m + n) % 2 = 1 ∧
      Z = m ^ 2 + n ^ 2 ∧ X * Y = 2 * m * n * (m - n) * (m + n) := by
  have hpt : PythagoreanTriple (X : ℤ) (Y : ℤ) (Z : ℤ) := by
    unfold PythagoreanTriple
    simp only [← sq]
    exact_mod_cast hpyth
  have hgcd : Int.gcd (X : ℤ) (Y : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop
  have hclass := hpt.isPrimitiveClassified_of_coprime hgcd
  obtain ⟨mZ, nZ, hm1, hcopZ, hpar⟩ := hclass
  let m := mZ.natAbs
  let n := nZ.natAbs
  have hm_sq : (m : ℤ) ^ 2 = mZ ^ 2 := Int.natAbs_sq mZ
  have hn_sq : (n : ℤ) ^ 2 = nZ ^ 2 := Int.natAbs_sq nZ
  have hZ_eq : Z = m ^ 2 + n ^ 2 := by
    have hZ2 : (Z : ℤ) ^ 2 = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ^ 2 := by
      rcases hm1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      · have : (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 = (Z : ℤ) ^ 2 := by exact_mod_cast hpyth
        push_cast; nlinarith only [this, hx, hy, hm_sq, hn_sq]
    have hZ_int : (Z : ℤ) = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) := by nlinarith only [hZ2, Int.natCast_nonneg Z, Int.natCast_nonneg (m ^ 2 + n ^ 2)]
    exact_mod_cast hZ_int
  have hXY : X * Y = 2 * m * n * (m ^ 2 - n ^ 2) ∨ X * Y = 2 * m * n * (n ^ 2 - m ^ 2) := by
    have hprod_abs : X * Y = 2 * m * n * (mZ ^ 2 - nZ ^ 2).natAbs := by
      have hprod : ((X * Y : ℕ) : ℤ) = (mZ ^ 2 - nZ ^ 2) * (2 * mZ * nZ) := by
        rcases hm1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · push_cast; rw [hx, hy]
        · push_cast; rw [hx, hy]; ring
      have habs := congrArg Int.natAbs hprod
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at habs
      change X * Y = (mZ ^ 2 - nZ ^ 2).natAbs * (2 * m * n) at habs
      linarith only [habs]
    by_cases hmn : n ≤ m
    · left
      have hsub : (mZ ^ 2 - nZ ^ 2).natAbs = m ^ 2 - n ^ 2 := by
        rw [← hm_sq, ← hn_sq]
        have h1 : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hmn 2)]; push_cast; rfl
        rw [← h1, Int.natAbs_natCast]
      rw [hsub] at hprod_abs; exact hprod_abs
    · right
      have hsub : (mZ ^ 2 - nZ ^ 2).natAbs = n ^ 2 - m ^ 2 := by
        rw [← hm_sq, ← hn_sq, ← Int.natAbs_neg, neg_sub]
        have hnm : m ≤ n := by omega
        have h1 : ((n ^ 2 - m ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hnm 2)]; push_cast; rfl
        rw [← h1, Int.natAbs_natCast]
      rw [hsub] at hprod_abs; exact hprod_abs
  have hcop_mn : m.Coprime n := by
    simpa [Nat.Coprime, m, n, Int.gcd] using hcopZ
  have hpar_mn : (m + n) % 2 = 1 := by
    have hmod_abs : ∀ z : ℤ, ∀ r : ℕ, z % 2 = (r : ℤ) → z.natAbs % 2 = r % 2 := by
      intro z r hz
      have h1 : ((z.natAbs ^ 2 : ℕ) : ℤ) % 2 = ((r ^ 2 : ℕ) : ℤ) % 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq, Nat.cast_pow, sq, sq, Int.mul_emod, hz]
      have h2 : z.natAbs ^ 2 % 2 = r ^ 2 % 2 := by exact_mod_cast h1
      rw [sq_mod_two, sq_mod_two] at h2
      exact h2
    rcases hpar with ⟨hm_par, hn_par⟩ | ⟨hm_par, hn_par⟩
    · have := hmod_abs mZ 0 hm_par; have := hmod_abs nZ 1 hn_par; omega
    · have := hmod_abs mZ 1 hm_par; have := hmod_abs nZ 0 hn_par; omega
  rcases hXY with hxy | hxy
  · have hpos : 0 < 2 * m * n * (m ^ 2 - n ^ 2) := by rw [← hxy]; positivity
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h] at hpos; simp at hpos
    have hlt : n < m := by
      by_contra h; push Not at h
      have : m ^ 2 - n ^ 2 = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2)
      rw [this] at hpos; simp at hpos
    refine ⟨m, n, hn_pos, hlt, hcop_mn, hpar_mn, hZ_eq, ?_⟩
    rw [hxy, Nat.sq_sub_sq]; ring
  · have hpos : 0 < 2 * m * n * (n ^ 2 - m ^ 2) := by rw [← hxy]; positivity
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h] at hpos; simp at hpos
    have hlt : m < n := by
      by_contra h; push Not at h
      have : n ^ 2 - m ^ 2 = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2)
      rw [this] at hpos; simp at hpos
    refine ⟨n, m, hm_pos, hlt, hcop_mn.symm, by omega, by linarith, ?_⟩
    rw [hxy, Nat.sq_sub_sq]; ring

/-- Pairwise coprimality of `m, n, m - n, m + n` when `m.Coprime n`, `n < m`, and `(m + n) % 2 = 1`. -/
lemma coprime_four_of_pyth {m n : ℕ} (hlt : n < m) (hcop : m.Coprime n) (hpar : (m + n) % 2 = 1) :
    m.Coprime (m - n) ∧ m.Coprime (m + n) ∧ n.Coprime (m - n) ∧ n.Coprime (m + n) ∧
    (m - n).Coprime (m + n) := by
  have hm_sub : m.Coprime (m - n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpms : p ∣ m - n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpn : p ∣ n := by
      have h1 : p ∣ m - (m - n) := Nat.dvd_sub hpm hpms
      rwa [Nat.sub_sub_self (by omega)] at h1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  have hm_add : m.Coprime (m + n) := by
    simpa [Nat.coprime_add_self_left] using hcop
  have hn_sub : n.Coprime (m - n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpms : p ∣ m - n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpm : p ∣ m := by
      have h1 : p ∣ (m - n) + n := dvd_add hpms hpn
      rwa [Nat.sub_add_cancel (by omega)] at h1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  have hn_add : n.Coprime (m + n) := by
    simpa [Nat.coprime_add_self_right] using hcop.symm
  have hsub_add : (m - n).Coprime (m + n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ m - n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ m + n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_odd : p ≠ 2 := by rintro rfl; omega
    have hp_2m : p ∣ 2 * m := by
      have : (m - n) + (m + n) = 2 * m := by omega
      rw [← this]; exact dvd_add hp1 hp2
    have hp_2n : p ∣ 2 * n := by
      have : (m + n) - (m - n) = 2 * n := by omega
      rw [← this]; exact Nat.dvd_sub hp2 hp1
    have hpm : p ∣ m := (hp.dvd_mul.mp hp_2m).resolve_left (fun h => hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hpn : p ∣ n := (hp.dvd_mul.mp hp_2n).resolve_left (fun h => hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  exact ⟨hm_sub, hm_add, hn_sub, hn_add, hsub_add⟩

/- ## Section 3: Helper Mod-8 Contradiction for `r^4 + s^4 = p * a^2` (`p ≡ 5 mod 8`) -/

private lemma no_r4_s4_mod8 {p a b c e : ℕ} (hp5 : p % 8 = 5) (ha_odd : a % 2 = 1)
    (hc_odd : c % 2 = 1) (he_odd : e % 2 = 1) (hcop : c.Coprime e)
    (h1 : c ^ 2 + 2 * b ^ 2 = p * a ^ 2) (h2 : p * a ^ 2 + 2 * b ^ 2 = e ^ 2) : False := by
  have hle : c ≤ e := by nlinarith only [h1, h2]
  let x := (e + c) / 2
  let y := (e - c) / 2
  have hxe : x + y = e := by omega
  have hxc : x = y + c := by omega
  have hxy_mul : x * y = b ^ 2 := by nlinarith only [h1, h2, hxe, hxc]
  have hxy_cop : x.Coprime y := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqx : q ∣ x := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqy : q ∣ y := hqd.trans (Nat.gcd_dvd_right _ _)
    have hqe : q ∣ e := hxe ▸ dvd_add hqx hqy
    have hqc : q ∣ c := by
      have : x - y = c := by omega
      rw [← this]; exact Nat.dvd_sub hqx hqy
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqc hqe)
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hxy_cop hxy_mul
  have hrs_eq : r ^ 4 + s ^ 4 = p * a ^ 2 := by
    have hsum : x ^ 2 + y ^ 2 = p * a ^ 2 := by nlinarith only [h1, h2, hxe, hxc]
    rw [hr, hs] at hsum
    linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring, show (s ^ 2) ^ 2 = s ^ 4 by ring]
  have hrs_par : (r + s) % 2 = 1 := by
    have hre : r ^ 2 + s ^ 2 = e := by omega
    have := sq_mod_two r
    have := sq_mod_two s
    omega
  have hlhs : (r ^ 4 + s ^ 4) % 8 = 1 := by
    have h1' := pow4_mod_eight r
    have h2' := pow4_mod_eight s
    have hr_c : r ^ 4 % 8 = if r % 2 = 0 then 0 else 1 := h1'
    have hs_c : s ^ 4 % 8 = if s % 2 = 0 then 0 else 1 := h2'
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
    simp [hr, hs] at hr_c hs_c <;> omega
  have hrhs : (p * a ^ 2) % 8 = 5 := by
    rw [Nat.mul_mod, hp5, odd_sq_mod_eight ha_odd]
  rw [hrs_eq] at hlhs
  omega

/- ## Section 4: Main Fermat–Genocchi Infinite Descent Theorem -/

/-- For `d ∈ {1, 2}`, `d = p` (prime `p ≡ 3 mod 8`), or `d = 2 * p` (prime `p ≡ 5 mod 8`),
there are no `u, v, w, z : ℕ` with `0 < w`, `z.Coprime w`, `u^2 + d * w^2 = z^2`, and
`z^2 + d * w^2 = v^2`. -/
theorem no_congruent_squares {d : ℕ}
    (hd : d = 1 ∨ d = 2 ∨ (d.Prime ∧ d % 8 = 3) ∨ ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ d = 2 * p) :
    ∀ z u v w : ℕ, 0 < w → z.Coprime w →
      u ^ 2 + d * w ^ 2 = z ^ 2 → z ^ 2 + d * w ^ 2 = v ^ 2 → False := by
  have hd_sf : ¬ 4 ∣ d := by
    rcases hd with rfl | rfl | ⟨hp, hp8⟩ | ⟨p, hp, hp8, rfl⟩
    · decide
    · decide
    · omega
    · omega
  have hd_pos : 0 < d := by
    rcases hd with rfl | rfl | ⟨hp, _⟩ | ⟨p, hp, _, rfl⟩
    · omega
    · omega
    · exact hp.pos
    · exact Nat.mul_pos (by omega) hp.pos
  have hd_sqfree : Squarefree d := by
    rcases hd with rfl | rfl | ⟨hp, _⟩ | ⟨p, hp, hp8, rfl⟩
    · exact squarefree_one
    · exact Nat.prime_two.squarefree
    · exact hp.squarefree
    · rw [Nat.squarefree_mul (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (by omega) h; omega))]
      exact ⟨Nat.prime_two.squarefree, hp.squarefree⟩
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro u v w hw hcop hu hv
    have hz_pos : 0 < z := by nlinarith only [hu, hw, hd_pos]
    have hz_odd : z % 2 = 1 := by
      by_contra hze
      have hz0 : z % 2 = 0 := by omega
      have hz4 : z ^ 2 % 4 = 0 := by simpa [hz0] using sq_mod_four z
      have hu4 := sq_mod_four u
      have hv4 := sq_mod_four v
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · simp only [hu0, hv0, ↓reduceIte] at hu4 hv4
        have h4dw : 4 ∣ d * w ^ 2 := by omega
        have h2w : 2 ∣ w := by
          by_contra hw2
          have hw1 : w % 2 = 1 := by omega
          have hw4 : w ^ 2 % 4 = 1 := by simpa [hw1] using sq_mod_four w
          have : (d * w ^ 2) % 4 = d % 4 := by rw [Nat.mul_mod, hw4]; simp
          omega
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (by omega) h2w)
      · simp only [hu0, hv1, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv0, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv1, one_ne_zero, ↓reduceIte] at hu4 hv4; omega
    have huv_odd : u % 2 = 1 ∧ v % 2 = 1 := by
      have hz4 : z ^ 2 % 4 = 1 := by simpa [hz_odd] using sq_mod_four z
      have hu4 := sq_mod_four u
      have hv4 := sq_mod_four v
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · simp only [hu0, hv0, ↓reduceIte] at hu4 hv4; omega
      · simp only [hu0, hv1, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv0, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · exact ⟨hu1, hv1⟩
    have hw_even : 2 ∣ w := by
      have hu8 : u ^ 2 % 8 = 1 := odd_sq_mod_eight huv_odd.1
      have hv8 : v ^ 2 % 8 = 1 := odd_sq_mod_eight huv_odd.2
      have h4dw : 4 ∣ d * w ^ 2 := by omega
      by_contra hw2
      have hw1 : w % 2 = 1 := by omega
      have hw4 : w ^ 2 % 4 = 1 := by simpa [hw1] using sq_mod_four w
      have : (d * w ^ 2) % 4 = d % 4 := by rw [Nat.mul_mod, hw4]; simp
      omega
    have huv_lt : u < v := by nlinarith only [hu, hv, hw, hd_pos]
    let X := (v + u) / 2
    let Y := (v - u) / 2
    have hXv : X + Y = v := by omega
    have hXu : X = Y + u := by omega
    have hX_pos : 0 < X := by omega
    have hY_pos : 0 < Y := by omega
    have hpyth : X ^ 2 + Y ^ 2 = z ^ 2 := by nlinarith only [hu, hv, hXv, hXu]
    have hXY_eq : 2 * X * Y = d * w ^ 2 := by nlinarith only [hu, hv, hXv, hXu]
    have hXY_cop : X.Coprime Y := by
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqX : q ∣ X := hqd.trans (Nat.gcd_dvd_left _ _)
      have hqY : q ∣ Y := hqd.trans (Nat.gcd_dvd_right _ _)
      have hqz2 : q ∣ z ^ 2 := by rw [← hpyth]; exact dvd_add (dvd_pow hqX (by omega)) (dvd_pow hqY (by omega))
      have hqz : q ∣ z := hq.dvd_of_dvd_pow hqz2
      have hq2 : q ≠ 2 := by rintro rfl; omega
      have hq2_dw : q ^ 2 ∣ d * w ^ 2 := by
        rw [← hXY_eq, sq]
        have : 2 * X * Y = 2 * (X * Y) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hqX hqY) 2
      have hqw : q ∣ w := by
        by_contra hnqw
        have hcop_qw : (q ^ 2).Coprime (w ^ 2) := (hq.coprime_iff_not_dvd.mpr hnqw).pow 2 2
        have hq2d : q ^ 2 ∣ d := hcop_qw.dvd_of_dvd_mul_right hq2_dw
        exact hq.not_isUnit (hd_sqfree q (by simpa [sq] using hq2d))
      exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqz hqw)
    obtain ⟨m, n, hn_pos, hlt, hcop_mn, hpar_mn, hz_eq, hXY_mn⟩ :=
      primitive_pythagorean_nat hXY_cop hX_pos hY_pos hpyth
    obtain ⟨hm_sub, hm_add, hn_sub, hn_add, hsub_add⟩ := coprime_four_of_pyth hlt hcop_mn hpar_mn
    let W := w / 2
    have h2W : 2 * W = w := by obtain ⟨k, hk⟩ := hw_even; omega
    have hW_pos : 0 < W := by omega
    have h4eq : m * n * (m - n) * (m + n) = d * W ^ 2 := by
      have h1 : 2 * X * Y = 4 * (m * n * (m - n) * (m + n)) := by
        rw [show 2 * X * Y = 2 * (X * Y) by ring, hXY_mn]; ring
      have h2 : d * w ^ 2 = 4 * (d * W ^ 2) := by
        rw [← h2W]; ring
      omega
    have hsub_odd : (m - n) % 2 = 1 := by omega
    have hadd_odd : (m + n) % 2 = 1 := hpar_mn
    have hcop_sq : ∀ {x y : ℕ}, (x ^ 2).Coprime (y ^ 2) → x.Coprime y := fun h =>
      (Nat.coprime_pow_left_iff (by omega) _ _).mp ((Nat.coprime_pow_right_iff (by omega) _ _).mp h)
    rcases hd with rfl | rfl | ⟨hp, hp8⟩ | ⟨p, hp, hp8, rfl⟩
    · -- Case 1: `d = 1`
      rw [one_mul] at h4eq
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨e, he⟩⟩ :=
        four_coprime_sq hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq
      have ha_lt : a < z := by
        have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
        have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
        have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
      have hab_cop : a.Coprime b := hcop_sq (ha ▸ hb ▸ hcop_mn)
      exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
    · -- Case 2: `d = 2`
      rcases four_coprime_prime_mul_sq Nat.prime_two hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq with
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
      · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
        have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
        omega
      · have ha_lt : a < z := by
          have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
          have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
          have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
        have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
        have hab_cop : a.Coprime b :=
          hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn)).2
        exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
      · omega
      · omega
    · -- Case 3: `d = p` prime, `p ≡ 3 (mod 8)`
      have hd2 : d % 2 = 1 := by omega
      rcases four_coprime_prime_mul_sq hp hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq with
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
      · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hc8 : c ^ 2 % 8 = 1 := odd_sq_mod_eight hc1
        have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
        have ha4 := sq_mod_four a
        have hd4 : d % 4 = 3 := by omega
        have hda4 : (d * a ^ 2) % 4 = 1 := by omega
        rw [Nat.mul_mod, hd4] at hda4
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
          (simp [h] at ha4; rw [ha4] at hda4; omega)
      · have ha_lt : a < z := by
          have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
          have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
          have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
        have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
        have hab_cop : a.Coprime b :=
          hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn)).2
        exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
      · have hc1 : c % 2 = 1 := by
          have : (d * c ^ 2) % 2 = 1 := by omega
          rw [Nat.mul_mod, sq_mod_two, hd2, one_mul, Nat.mod_mod] at this; exact this
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hdc8 : (d * c ^ 2) % 8 = 3 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
        have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
        have ha8 := sq_mod_eight a
        have hb8 := sq_mod_eight b
        omega
      · have he1 : e % 2 = 1 := by
          have : (d * e ^ 2) % 2 = 1 := by omega
          rw [Nat.mul_mod, sq_mod_two, hd2, one_mul, Nat.mod_mod] at this; exact this
        have hde4 : (d * e ^ 2) % 4 = 3 := by
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          rw [Nat.mul_mod, he4]; omega
        have ha4 := sq_mod_four a
        have hb4 := sq_mod_four b
        have ha_cases : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] at ha4 <;> omega
        have hb_cases : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h] at hb4 <;> omega
        omega
    · -- Case 4: `d = 2 * p`, `p` prime, `p ≡ 5 (mod 8)`
      have hp2 : p % 2 = 1 := by omega
      by_cases hm_even : m % 2 = 0
      · let m' := m / 2
        have hm2 : m = 2 * m' := by omega
        have h4eq' : m' * n * (m - n) * (m + n) = p * W ^ 2 := by
          have h1 : 2 * (m' * n * (m - n) * (m + n)) = 2 * (p * W ^ 2) := by
            rw [← mul_assoc 2 p (W ^ 2), ← h4eq, hm2]; ring
          omega
        have hcop_m'n : m'.Coprime n := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hcop_mn
        have hcop_m's : m'.Coprime (m - n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hm_sub
        have hcop_m'a : m'.Coprime (m + n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hm_add
        rcases four_coprime_prime_mul_sq hp hcop_m'n hcop_m's hcop_m'a hn_sub hn_add hsub_add h4eq' with
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          omega
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          omega
        · have hc1 : c % 2 = 1 := by
            have : (p * c ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hpc8 : (p * c ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
          have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
          have ha8 := sq_mod_eight a
          omega
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by
            have : (p * e ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have hc8 : c ^ 2 % 8 = 1 := odd_sq_mod_eight hc1
          have hpe8 : (p * e ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight he1]
          have ha8 := sq_mod_eight a
          omega
      · let n' := n / 2
        have hn2 : n = 2 * n' := by omega
        have h4eq' : m * n' * (m - n) * (m + n) = p * W ^ 2 := by
          have h1 : 2 * (m * n' * (m - n) * (m + n)) = 2 * (p * W ^ 2) := by
            rw [← mul_assoc 2 p (W ^ 2), ← h4eq, hn2]; ring
          omega
        have hcop_mn' : m.Coprime n' := Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hcop_mn
        have hcop_n's : n'.Coprime (m - n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hn_sub
        have hcop_n'a : n'.Coprime (m + n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hn_add
        rcases four_coprime_prime_mul_sq hp hcop_mn' hm_sub hm_add hcop_n's hcop_n'a hsub_add h4eq' with
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
        · have ha1 : a % 2 = 1 := by
            have : (p * a ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hce_cop : c.Coprime e := hcop_sq (hc ▸ he ▸ hsub_add)
          exact no_r4_s4_mod8 (b := b) hp8 ha1 hc1 he1 hce_cop (by omega) (by omega)
        · have ha_lt : a < z := by
            have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
            have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
            have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
          have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
          have hab_cop : a.Coprime b :=
            hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn')).2
          exact ih a ha_lt c e b hb_pos hab_cop (by rw [mul_assoc]; omega) (by rw [mul_assoc]; omega)
        · have ha1 : a % 2 = 1 := by have := sq_mod_two a; omega
          have hc1 : c % 2 = 1 := by
            have : (p * c ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have ha8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha1
          have hpc8 : (p * c ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
          have hb8 := sq_mod_eight b
          omega
        · have ha1 : a % 2 = 1 := by have := sq_mod_two a; omega
          have he1 : e % 2 = 1 := by
            have : (p * e ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have ha8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha1
          have hpe8 : (p * e ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight he1]
          have hb8 := sq_mod_eight b
          omega

end FermatDescent

namespace ECToSquares

/-- If the square of a rational number `q` equals an integer `n`, then `q.den = 1`. -/
lemma rat_den_eq_one_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) : q.den = 1 := by
  have h1 : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at h
    exact h
  have h2 : q.num ^ 2 = n * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨n * q.den, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    have hnat : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hnat)
  have hcop2 : IsCoprime (q.den : ℤ) (q.num ^ 2) := hcop.pow_right
  have hu : IsUnit (q.den : ℤ) := isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
  have hnat_u : q.den = 1 := by
    have := Int.natAbs_eq_iff.mp (Int.isUnit_iff_natAbs_eq.mp hu)
    omega
  exact hnat_u

/-- If `q ^ 2 = (n : ℚ)` for `n : ℕ`, then `q.num.natAbs ^ 2 = n`. -/
lemma rat_num_natAbs_sq_eq_of_sq_eq_nat {q : ℚ} {n : ℕ} (h : q ^ 2 = (n : ℚ)) :
    q.num.natAbs ^ 2 = n := by
  have hden : q.den = 1 := rat_den_eq_one_of_sq_eq_int (n := (n : ℤ)) (by simpa using h)
  have hq : q = (q.num : ℚ) := by
    rw [← Rat.num_div_den q, hden]
    simp
  rw [hq] at h
  have hz : q.num ^ 2 = (n : ℤ) := by exact_mod_cast h
  have hnat : (q.num.natAbs : ℤ) ^ 2 = (n : ℤ) := by
    rw [Int.natAbs_sq, hz]
  exact_mod_cast hnat

/-- **Elliptic-curve-to-congruent-squares bridge:**
    If there are no coprime `u, v, w, z : ℕ` (`0 < w`) with `u^2 + d*w^2 = z^2` and
    `z^2 + d*w^2 = v^2`, then every rational point on `E_d : y^2 = x^3 - d^2 x` has order
    dividing `2`. -/
theorem two_nsmul_eq_zero_of_no_congruent_squares (d : ℕ)
    (hno : ∀ u v w z : ℕ, 0 < w → z.Coprime w →
      u ^ 2 + d * w ^ 2 = z ^ 2 → z ^ 2 + d * w ^ 2 = v ^ 2 → False)
    (P : (⟨0, 0, 0, -((d : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point) :
    (2 : ℕ) • P = 0 := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -((d : ℚ) ^ 2), 0⟩
  cases P with
  | zero =>
    change (2 : ℕ) • (0 : W.toAffine.Point) = 0
    exact nsmul_zero 2
  | some x y hns =>
    have hy2 : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x := by
      have heq := hns.left
      simp only [WeierstrassCurve.Affine.equation_iff] at heq
      linarith
    by_cases hy0 : y = 0
    · -- When `y = 0`, `-P = P`, so `2 • P = P + P = P + (-P) = 0`.
      have hneg : -(WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some x y hns := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        congr 1
        simp [WeierstrassCurve.Affine.negY, hy0]
      rw [two_nsmul]
      nth_rw 2 [← hneg]
      exact add_neg_cancel _
    · -- When `y ≠ 0`, build `r^2 - d = s^2` and `r^2 + d = t^2` in `ℚ`, then clear denominators!
      exfalso
      let r : ℚ := (x ^ 2 + (d : ℚ) ^ 2) / (2 * y)
      let s : ℚ := (x ^ 2 - 2 * (d : ℚ) * x - (d : ℚ) ^ 2) / (2 * y)
      let t : ℚ := (x ^ 2 + 2 * (d : ℚ) * x - (d : ℚ) ^ 2) / (2 * y)
      have h2y : (2 : ℚ) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
      have hrs : r ^ 2 - (d : ℚ) = s ^ 2 := by
        dsimp only [r, s]
        field_simp [h2y]
        linear_combination -4 * (d : ℚ) * hy2
      have hrt : r ^ 2 + (d : ℚ) = t ^ 2 := by
        dsimp only [r, t]
        field_simp [h2y]
        linear_combination 4 * (d : ℚ) * hy2
      let w : ℕ := r.den
      let z : ℕ := r.num.natAbs
      have hw_pos : 0 < w := r.pos
      have hzw_cop : z.Coprime w := r.reduced
      have hrw_sq : (r * (w : ℚ)) ^ 2 = (z : ℚ) ^ 2 := by
        have h1 : r * (w : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
        rw [h1]
        have hz : ((z ^ 2 : ℕ) : ℤ) = r.num ^ 2 := Int.natAbs_sq r.num
        have hzQ : ((z ^ 2 : ℕ) : ℚ) = (r.num : ℚ) ^ 2 := by exact_mod_cast hz
        push_cast at hzQ
        exact hzQ.symm
      have hsw_sq : (s * (w : ℚ)) ^ 2 = ((z ^ 2 : ℕ) : ℚ) - ((d * w ^ 2 : ℕ) : ℚ) := by
        rw [mul_pow, ← hrs, sub_mul, ← mul_pow, hrw_sq]
        push_cast
        ring
      have htw_sq : (t * (w : ℚ)) ^ 2 = ((z ^ 2 + d * w ^ 2 : ℕ) : ℚ) := by
        rw [mul_pow, ← hrt, add_mul, ← mul_pow, hrw_sq]
        push_cast
        ring
      have hdw_le_z : d * w ^ 2 ≤ z ^ 2 := by
        have hnn : (0 : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) - ((d * w ^ 2 : ℕ) : ℚ) := by
          rw [← hsw_sq]; positivity
        have hleQ : ((d * w ^ 2 : ℕ) : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) := sub_nonneg.mp hnn
        exact_mod_cast hleQ
      have hsw_sq_nat : (s * (w : ℚ)) ^ 2 = ((z ^ 2 - d * w ^ 2 : ℕ) : ℚ) := by
        rw [hsw_sq, Nat.cast_sub hdw_le_z]
      let u : ℕ := (s * (w : ℚ)).num.natAbs
      let v : ℕ := (t * (w : ℚ)).num.natAbs
      have hu_eq : u ^ 2 = z ^ 2 - d * w ^ 2 :=
        rat_num_natAbs_sq_eq_of_sq_eq_nat hsw_sq_nat
      have hv_eq : v ^ 2 = z ^ 2 + d * w ^ 2 :=
        rat_num_natAbs_sq_eq_of_sq_eq_nat htw_sq
      exact hno u v w z hw_pos hzw_cop (by omega) hv_eq.symm

end ECToSquares

end ElementaryDescent

private lemma congruent_isElliptic {n : ℕ} (hn : n ≠ 0) :
    (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).Δ = 64 * (n : ℚ) ^ 6 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hnq)

private lemma isOfFinAddOrder_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {x : A} (hx : IsOfFinAddOrder (e x)) : IsOfFinAddOrder x := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hx ⊢
  obtain ⟨m, hm, hmx⟩ := hx
  refine ⟨m, hm, e.injective ?_⟩
  simpa only [map_nsmul, map_zero] using hmx

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H1 := by
  intro h1 h2 h3 n v L hsq hL hord P
  have hn0 : n ≠ 0 := hsq.ne_zero
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩
  haveI : E.IsElliptic := congruent_isElliptic hn0
  obtain ⟨e, _⟩ := geometric_variableChange_equiv E v
  suffices hQ : IsOfFinAddOrder (e P) from isOfFinAddOrder_of_addEquiv e hQ
  have hnot4 : ¬ (2 * 2 : ℕ) ∣ n := Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two
  by_cases helem : n = 1 ∨ n = 2 ∨ (n.Prime ∧ n % 8 = 3) ∨
      (∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ n = 2 * p)
  · have h2Q : (2 : ℕ) • (e P) = 0 :=
      ECToSquares.two_nsmul_eq_zero_of_no_congruent_squares n
        (fun u v w z hw hcop hu hv ↦
          FermatDescent.no_congruent_squares helem z u v w hw hcop hu hv) (e P)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, h2Q⟩
  · obtain ⟨M, hMdiff, hMagree, hMneg⟩ := h1 n hsq
    have hLfun : (v • E).LFunction = E.LFunction := LFunction_variableChange E v
    have hLser : ∀ s : ℂ, (v • E).LSeries s = E.LSeries s := fun s ↦ by
      simp only [WeierstrassCurve.LSeries, hLfun]
    have hM1 : M 1 ≠ 0 :=
      modular_ne_zero_of_order_zero hLser hL hord (fun z ↦ hMdiff.analyticAt z) hMagree
    by_cases h5 : 5 ≤ n % 8
    · exact False.elim (hM1 (hMneg h5))
    · have hmod : n % 8 = 2 ∨ (n % 8 = 1 ∨ n % 8 = 3) := by omega
      rcases hmod with hmod2 | hmod13
      · have hnot2 : ¬ (n = 2 ∨ ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ n = 2 * p) := by
          rintro (rfl | hp)
          · exact helem (Or.inr (Or.inl rfl))
          · exact helem (Or.inr (Or.inr (Or.inr hp)))
        exact h2 n hsq hmod2 hnot2 M hMdiff hMagree hM1 (e P)
      · have hgt2 : 2 < n := by
          have hn1 : n ≠ 1 := fun h ↦ helem (Or.inl h)
          have hn2 : n ≠ 2 := fun h ↦ helem (Or.inr (Or.inl h))
          omega
        have hnot3 : ¬ (n.Prime ∧ n % 8 = 3) := fun h ↦ helem (Or.inr (Or.inr (Or.inl h)))
        exact h3 n hsq hgt2 hmod13 hnot3 M hMdiff hMagree hM1 (e P)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2_H1_R1
