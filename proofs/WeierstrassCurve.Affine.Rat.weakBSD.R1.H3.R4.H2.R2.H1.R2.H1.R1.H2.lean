import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H1.R1
-- Credit: @granaria

/-
# Elementary proof of `LSeriesSummable (fun n ↦ (W.LFunction n : ℂ)) 3` over `ℚ`

We prove hypothesis `H2` of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H1.R1`
completely elementarily, without needing the Hasse bound:
1. Over any finite field `F` of cardinality `q`, every affine Weierstrass curve satisfies
   `1 ≤ #V(F) ≤ 2 q + 1`, so `|q + 1 - #V(F)| ≤ q`.
2. Consequently, at every rational prime `p`, the coefficients of the local Euler power series
   satisfy `|c_k| ≤ (p + 1)^k ≤ (p^(7/4))^k` (using `(p + 1)^4 ≤ p^7` for all `p ≥ 2`).
3. Combining the local bounds over finite Euler products yields `|W.LFunction n| ≤ n^(7/4)`
   for every `n : ℕ`.
4. Hence `‖LSeries.term (fun n ↦ (W.LFunction n : ℂ)) 3 n‖ ≤ n^(-5/4)`, which is summable.
-/

namespace RatLSeriesAtThree

open Polynomial WeierstrassCurve ArithmeticFunction IsDedekindDomain Filter
open scoped NumberField

private lemma point_card_le_two_mul_add_one {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let Q (x : F) : F[X] :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hQ_deg : ∀ x : F, (Q x).natDegree = 2 := by
    intro x
    have hdeg_le : (Q x).natDegree ≤ 2 := by
      unfold Q
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · rw [natDegree_C]; omega
    have hdeg_ge : 2 ≤ (Q x).natDegree := by
      have hcoeff : (Q x).coeff 2 = 1 := by
        simp only [Q, coeff_sub, coeff_add, coeff_X_pow, ↓reduceIte, coeff_C_mul_X, coeff_C]
        norm_num
      exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    omega
  have hQ_ne : ∀ x : F, Q x ≠ 0 := fun x h ↦ by
    have := hQ_deg x
    rw [h, natDegree_zero] at this
    omega
  have hmem : ∀ (x y : F), W.Equation x y → y ∈ (Q x).roots.toFinset := by
    intro x y hxy
    rw [Multiset.mem_toFinset, mem_roots (hQ_ne x), IsRoot.def]
    simp only [Q, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [WeierstrassCurve.Affine.equation_iff] at hxy
    linear_combination hxy
  let T := Option (Σ x : F, {y : F // y ∈ (Q x).roots.toFinset})
  let φ : W.Point → T
    | .zero => none
    | .some x y h => some ⟨x, ⟨y, hmem x y h.1⟩⟩
  have hφ : Function.Injective φ := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [φ] at h
    · simp [φ] at h
    · cases h; rfl
  let _ : Fintype W.Point := Fintype.ofInjective φ hφ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcardT : Fintype.card T = (∑ x : F, ((Q x).roots.toFinset).card) + 1 := by
    simp only [T, Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]
  calc Fintype.card W.Point
      ≤ Fintype.card T := Fintype.card_le_of_injective φ hφ
    _ = (∑ x : F, ((Q x).roots.toFinset).card) + 1 := hcardT
    _ ≤ (∑ _x : F, 2) + 1 := by
        gcongr with x
        calc ((Q x).roots.toFinset).card ≤ Multiset.card (Q x).roots := Multiset.toFinset_card_le _
          _ ≤ (Q x).natDegree := card_roots' (Q x)
          _ = 2 := hQ_deg x
    _ = 2 * Fintype.card F + 1 := by simp [mul_comm]

private lemma one_le_point_card {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) : 1 ≤ Nat.card W.Point := by
  have hfin : Finite W.Point := by
    classical
    let _ : Fintype F := Fintype.ofFinite F
    let f : W.Point → Option (F × F)
      | .zero => none
      | .some x y _ => some (x, y)
    refine Finite.of_injective f ?_
    rintro (_ | ⟨x₁, y₁, _⟩) (_ | ⟨x₂, y₂, _⟩) h <;> simp_all [f]
  have : Nonempty W.Point := ⟨.zero⟩
  exact Nat.card_pos

private lemma localPolynomial_coeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPowerSeries_mul_eq_one {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    (W.localPolynomial R : PowerSeries ℤ) * W.localPowerSeries R = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  apply PowerSeries.mul_invOfUnit
  rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  rfl

private lemma localPowerSeries_constantCoeff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  have h := congrArg PowerSeries.constantCoeff (localPowerSeries_mul_eq_one (R := R) W)
  rw [map_mul, map_one, Polynomial.constantCoeff_coe, localPolynomial_coeff_zero, one_mul] at h
  exact h

private lemma local_cases {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    let V := (W.minimal R).reduction R
    let q := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := q + 1 - (Nat.card V.toAffine.Point : ℤ)
    ((1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C (q : ℤ) * PowerSeries.X ^ 2) * W.localPowerSeries R = 1) ∨
      ∀ k, |(W.localPowerSeries R).coeff k| ≤ 1 := by
  classical
  dsimp only
  set q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hmul := localPowerSeries_mul_eq_one (R := R) W
  set W' := W.minimal R
  set a : ℤ := (q : ℤ) + 1 - (Nat.card (W'.reduction R).toAffine.Point : ℤ)
  have hpoly : W.localPolynomial R =
      if W'.HasGoodReduction R then 1 - C a * X + C (q : ℤ) * X ^ 2
      else if W'.HasSplitMultiplicativeReduction R then 1 - X
      else if W'.HasMultiplicativeReduction R then 1 + X
      else 1 := rfl
  rw [hpoly] at hmul
  split_ifs at hmul with h1 h2 h3
  · left
    simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow] using hmul
  · right
    intro k
    have hrec : ∀ n : ℕ, (W.localPowerSeries R).coeff n = 1 := by
      intro n
      induction n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        exact localPowerSeries_constantCoeff W
      | succ m ih =>
        have h := congrArg (PowerSeries.coeff (m + 1)) hmul
        simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul,
          map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte] at h
        linarith
    rw [hrec k, abs_one]
  · right
    intro k
    have hrec : ∀ n : ℕ, |(W.localPowerSeries R).coeff n| = 1 := by
      intro n
      induction n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, localPowerSeries_constantCoeff W, abs_one]
      | succ m ih =>
        have h := congrArg (PowerSeries.coeff (m + 1)) hmul
        simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, add_mul, one_mul,
          map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte] at h
        have : (W.localPowerSeries R).coeff (m + 1) = -(W.localPowerSeries R).coeff m := by linarith
        rw [this, abs_neg, ih]
    rw [hrec k]
  · right
    simp only [Polynomial.coe_one, one_mul] at hmul
    intro k
    rw [hmul, PowerSeries.coeff_one]
    split_ifs <;> simp

private lemma inv_quadratic_coeff_bound_add_one {a q : ℤ} {g : PowerSeries ℤ}
    (hq : 2 ≤ q) (ha : |a| ≤ q)
    (hmul : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    ∀ k : ℕ, (|g.coeff k| : ℝ) ≤ ((q : ℝ) + 1) ^ k := by
  have hrec : ∀ n : ℕ, g.coeff n - (if n = 0 then 0 else a * g.coeff (n - 1)) +
      (if n < 2 then 0 else q * g.coeff (n - 2)) = if n = 0 then 1 else 0 := by
    intro n
    have h := congrArg (PowerSeries.coeff n) hmul
    rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_one] at h
    have h1 : PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X * g) =
        if n = 0 then 0 else a * g.coeff (n - 1) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      cases n with
      | zero => simp
      | succ m => simp [PowerSeries.coeff_succ_X_mul]
    have h2 : PowerSeries.coeff n (PowerSeries.C q * PowerSeries.X ^ 2 * g) =
        if n < 2 then 0 else q * g.coeff (n - 2) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, sq, mul_assoc]
      match n with
      | 0 => simp
      | 1 => simp [PowerSeries.coeff_succ_X_mul]
      | m + 2 => simp [PowerSeries.coeff_succ_X_mul]
    rw [h1, h2] at h
    exact h
  have hg0 : g.coeff 0 = 1 := by
    have h0 := hrec 0
    simp only [↓reduceIte, sub_zero, show (0 : ℕ) < 2 by omega, add_zero] at h0
    exact h0
  have hg1 : g.coeff 1 = a := by
    have h1 := hrec 1
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, show (1 : ℕ) < 2 by omega, add_zero, hg0,
      mul_one] at h1
    linarith
  have hgstep : ∀ m : ℕ, g.coeff (m + 2) = a * g.coeff (m + 1) - q * g.coeff m := by
    intro m
    have hm2 := hrec (m + 2)
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel_right, show ¬(m + 2 < 2) by omega] at hm2
    have : m + 2 - 1 = m + 1 := by omega
    rw [this] at hm2
    linarith
  have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast (show 0 ≤ q by omega)
  have haR : |(a : ℝ)| ≤ (q : ℝ) := by exact_mod_cast ha
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [hg0]
  | one => simp only [hg1, pow_one]; linarith
  | more m hm0 hm1 =>
    rw [hgstep, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    calc
      |(a : ℝ) * (g.coeff (m + 1) : ℝ) - (q : ℝ) * (g.coeff m : ℝ)|
          ≤ |(a : ℝ) * (g.coeff (m + 1) : ℝ)| + |(q : ℝ) * (g.coeff m : ℝ)| := abs_sub _ _
      _ ≤ (q : ℝ) * ((q : ℝ) + 1) ^ (m + 1) + (q : ℝ) * ((q : ℝ) + 1) ^ m := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0]
        gcongr
      _ = ((q : ℝ) * ((q : ℝ) + 1) + (q : ℝ)) * ((q : ℝ) + 1) ^ m := by ring
      _ ≤ ((q : ℝ) + 1) ^ 2 * ((q : ℝ) + 1) ^ m := by
        gcongr
        nlinarith
      _ = ((q : ℝ) + 1) ^ (m + 2) := by ring

private lemma add_one_le_rpow_seven_fourths {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) + 1 ≤ (q : ℝ) ^ (7 / 4 : ℝ) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hpow : ((q : ℝ) + 1) ^ 4 ≤ ((q : ℝ) ^ (7 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_mul_natCast hq0]
    norm_num
    have hdiff : (q : ℝ) ^ 7 - ((q : ℝ) + 1) ^ 4 =
        ((q : ℝ) - 2) * ((q : ℝ) ^ 6 + 2 * (q : ℝ) ^ 5 + 4 * (q : ℝ) ^ 4 +
          7 * (q : ℝ) ^ 3 + 10 * (q : ℝ) ^ 2 + 14 * (q : ℝ) + 24) + 47 := by ring
    have hpos : 0 ≤ ((q : ℝ) - 2) * ((q : ℝ) ^ 6 + 2 * (q : ℝ) ^ 5 + 4 * (q : ℝ) ^ 4 +
          7 * (q : ℝ) ^ 3 + 10 * (q : ℝ) ^ 2 + 14 * (q : ℝ) + 24) := by positivity
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp hpow

private lemma residueCard_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      Rat.HeightOneSpectrum.natGenerator v := by
  have : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hIJ : IsLocalRing.maximalIdeal ℤ_[Rat.HeightOneSpectrum.primesEquiv v] =
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)).map
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv :=
    (IsLocalRing.eq_maximalIdeal
      (Ideal.map_isMaximal_of_equiv
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv)).symm
  have h2 : Nat.card (ℤ_[Rat.HeightOneSpectrum.primesEquiv v] ⧸
      IsLocalRing.maximalIdeal ℤ_[Rat.HeightOneSpectrum.primesEquiv v]) =
      Nat.card (ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    Nat.card_congr PadicInt.residueField.toEquiv
  show Nat.card (v.adicCompletionIntegers ℚ ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ)) = _
  rw [Nat.card_congr (Ideal.quotientEquiv (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      (IsLocalRing.maximalIdeal ℤ_[Rat.HeightOneSpectrum.primesEquiv v])
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv hIJ).toEquiv, h2,
    Nat.card_eq_fintype_card, ZMod.card]
  rfl

private lemma natGenerator_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Rat.HeightOneSpectrum.natGenerator v) := by
  intro v₁ v₂ h
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  exact Subtype.ext h

private lemma convolution_majorant {a b : ArithmeticFunction ℤ} {u v : ℕ → ℝ}
    (ha : ∀ n, |(a n : ℝ)| ≤ u n) (hb : ∀ n, |(b n : ℝ)| ≤ v n) (n : ℕ) :
    |((a * b) n : ℝ)| ≤ LSeries.convolution u v n := by
  rw [ArithmeticFunction.mul_apply, Int.cast_sum, LSeries.convolution_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))

private lemma large_product {ι : Type*} (f : ι → ArithmeticFunction ℤ)
    (z : ι → ArithmeticFunction ℕ) (s : Finset ι) (d : ℝ)
    (hp : ∀ p ∈ s, ∀ n : ℕ, |(f p n : ℝ)| ≤ (n : ℝ) ^ d * z p n) :
    ∀ n : ℕ, |((∏ p ∈ s, f p) n : ℝ)| ≤ (n : ℝ) ^ d * (∏ p ∈ s, z p) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    by_cases hn : n = 1 <;> simp [hn]
  | @insert p s hn ih =>
    intro n
    rw [Finset.prod_insert hn, Finset.prod_insert hn]
    refine (convolution_majorant (hp p (by simp))
      (ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))) n).trans ?_
    rw [LSeries.convolution_def, ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have he := (Nat.mem_divisorsAntidiagonal.mp hij).1
    rw [Nat.cast_mul, mul_mul_mul_comm, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ← Nat.cast_mul, he]

private lemma prod_zeta_rat_spec (s : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    let z (p : HeightOneSpectrum (𝓞 ℚ)) : ArithmeticFunction ℕ :=
      ArithmeticFunction.ofPowerSeries (Rat.HeightOneSpectrum.natGenerator p)
        (PowerSeries.mk fun _ ↦ (1 : ℕ))
    ∀ m : ℕ, (∏ p ∈ s, z p) m = 0 ∨
      ((∏ p ∈ s, z p) m = 1 ∧ m ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ m → ∃ p ∈ s, Rat.HeightOneSpectrum.natGenerator p = r) := by
  classical
  intro z
  induction s using Finset.induction_on with
  | empty =>
    intro m
    rw [Finset.prod_empty]
    by_cases hm : m = 1
    · subst hm
      right
      refine ⟨by simp, one_ne_zero, fun r hr hd ↦ absurd (Nat.dvd_one.mp hd) hr.ne_one⟩
    · left
      exact ArithmeticFunction.one_apply_ne hm
  | @insert p s hp ih =>
    intro m
    rw [Finset.prod_insert hp]
    by_cases hm : m = 0
    · subst hm; left; simp
    set q := Rat.HeightOneSpectrum.natGenerator p
    have hq_prime : q.Prime := Rat.HeightOneSpectrum.prime_natGenerator p
    have hq1 : 1 < q := hq_prime.one_lt
    set k := m.factorization q
    set d₁ := q ^ k
    have hd₁_dvd : d₁ ∣ m := Nat.ordProj_dvd m q
    set d₂ := m / d₁
    have hd₁_mul_d₂ : d₁ * d₂ = m := Nat.mul_div_cancel' hd₁_dvd
    have hd_mem : (d₁, d₂) ∈ m.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨hd₁_mul_d₂, hm⟩
    have hsum_single : (z p * ∏ r ∈ s, z r) m = z p d₁ * (∏ r ∈ s, z r) d₂ := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_single (d₁, d₂) (fun x hx hne ↦ ?_) (fun h ↦ absurd hd_mem h)
      by_contra hnz
      have hzp_ne : z p x.1 ≠ 0 := left_ne_zero_of_mul hnz
      have hzs_ne : (∏ r ∈ s, z r) x.2 ≠ 0 := right_ne_zero_of_mul hnz
      have hx1_pow : ∃ j : ℕ, q ^ j = x.1 := by
        by_contra hno
        apply hzp_ne
        change ArithmeticFunction.ofPowerSeries q (PowerSeries.mk fun _ ↦ (1 : ℕ)) x.1 = 0
        rw [ArithmeticFunction.ofPowerSeries_apply hq1, Function.extend_apply' _ _ _ hno, Pi.zero_apply]
      obtain ⟨j, hj⟩ := hx1_pow
      rcases ih x.2 with h0 | ⟨_, hx2_ne, hx2_primes⟩
      · exact hzs_ne h0
      · have hq_ndvd : ¬ q ∣ x.2 := by
          intro hdvd
          obtain ⟨r, hrs, hrq⟩ := hx2_primes q hq_prime hdvd
          exact hp (natGenerator_injective hrq ▸ hrs)
        have hmul : q ^ j * x.2 = m := hj.symm ▸ (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hj_eq : j = k := by
          have hfac := congrArg (fun n : ℕ ↦ n.factorization q) hmul
          rw [Nat.factorization_mul (pow_ne_zero j hq_prime.ne_zero) hx2_ne,
            Finsupp.add_apply, hq_prime.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hq_ndvd, add_zero] at hfac
          exact hfac
        have hx1_eq : x.1 = d₁ := hj.symm.trans (congrArg (q ^ ·) hj_eq)
        have hx2_eq : x.2 = d₂ := by
          have := (Nat.mem_divisorsAntidiagonal.mp hx).1
          rw [hx1_eq] at this
          exact mul_left_cancel₀ (pow_ne_zero k hq_prime.ne_zero) (this.trans hd₁_mul_d₂.symm)
        exact hne (Prod.ext hx1_eq hx2_eq)
    rw [hsum_single]
    have hzp_d1 : z p d₁ = 1 := by
      change ArithmeticFunction.ofPowerSeries q (PowerSeries.mk fun _ ↦ (1 : ℕ)) (q ^ k) = 1
      rw [ArithmeticFunction.ofPowerSeries_apply_pow hq1, PowerSeries.coeff_mk]
    rw [hzp_d1, one_mul]
    rcases ih d₂ with h0 | ⟨h1, _, hprimes⟩
    · exact Or.inl h0
    · right
      refine ⟨h1, hm, fun r hr hdvd ↦ ?_⟩
      rw [← hd₁_mul_d₂] at hdvd
      rcases hr.dvd_mul.mp hdvd with hd1 | hd2
      · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_prime).mp (hr.dvd_of_dvd_pow hd1)
        exact ⟨p, Finset.mem_insert_self p s, hrq.symm⟩
      · obtain ⟨v, hvs, hv⟩ := hprimes r hr hd2
        exact ⟨v, Finset.mem_insert_of_mem hvs, hv⟩

private lemma LFunction_rat_bound (W : WeierstrassCurve ℚ) (n : ℕ) :
    |(W.LFunction n : ℝ)| ≤ (n : ℝ) ^ (7 / 4 : ℝ) := by
  classical
  let P := HeightOneSpectrum (𝓞 ℚ)
  let q (p : P) := Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
  let g (p : P) := (W.baseChange (p.adicCompletion ℚ)).localPowerSeries (p.adicCompletionIntegers ℚ)
  let f (p : P) := ArithmeticFunction.ofPowerSeries (q p) (g p)
  let z (p : P) := ArithmeticFunction.ofPowerSeries (Rat.HeightOneSpectrum.natGenerator p)
    (PowerSeries.mk fun _ ↦ (1 : ℕ))
  have hq_eq (p : P) : q p = Rat.HeightOneSpectrum.natGenerator p := residueCard_rat p
  have hq_prime (p : P) : (q p).Prime := hq_eq p ▸ Rat.HeightOneSpectrum.prime_natGenerator p
  have hq1 (p : P) : 1 < q p := (hq_prime p).one_lt
  have hq2 (p : P) : 2 ≤ q p := (hq_prime p).two_le
  have hNorth : Northcott q := by
    refine ⟨fun B ↦ ?_⟩
    have hfun : q = Rat.HeightOneSpectrum.natGenerator := funext hq_eq
    rw [hfun]
    exact (Set.finite_le_nat B).preimage natGenerator_injective.injOn
  have hpoint (p : P) (m : ℕ) : |(f p m : ℝ)| ≤ (m : ℝ) ^ (7 / 4 : ℝ) * z p m := by
    by_cases hm : ∃ k : ℕ, q p ^ k = m
    · obtain ⟨k, rfl⟩ := hm
      change |(ofPowerSeries (q p) (g p) (q p ^ k) : ℝ)| ≤
        ((q p ^ k : ℕ) : ℝ) ^ (7 / 4 : ℝ) *
          (ofPowerSeries (Rat.HeightOneSpectrum.natGenerator p) _ (q p ^ k) : ℕ)
      rw [← hq_eq p, ofPowerSeries_apply_pow (hq1 p), ofPowerSeries_apply_pow (hq1 p),
        PowerSeries.coeff_mk, Nat.cast_one, mul_one, Nat.cast_pow,
        ← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm (k : ℝ) (7 / 4 : ℝ),
        Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      let R := p.adicCompletionIntegers ℚ
      let Wp := W.baseChange (p.adicCompletion ℚ)
      have hcoeff : |((g p).coeff k : ℝ)| ≤ ((q p : ℝ) + 1) ^ k := by
        rcases local_cases (R := R) Wp with hm_eq | hb
        · have hfin : Finite (IsLocalRing.ResidueField R) :=
            Nat.finite_of_card_ne_zero (show q p ≠ 0 by have := hq1 p; omega)
          have h1 := one_le_point_card ((Wp.minimal R).reduction R).toAffine
          have h2 : Nat.card ((Wp.minimal R).reduction R).toAffine.Point ≤ 2 * q p + 1 :=
            point_card_le_two_mul_add_one ((Wp.minimal R).reduction R).toAffine
          have ha : |(q p : ℤ) + 1 - (Nat.card ((Wp.minimal R).reduction R).toAffine.Point : ℤ)| ≤
              (q p : ℤ) := abs_le.mpr (by omega)
          have hb_pow := inv_quadratic_coeff_bound_add_one (by exact_mod_cast hq2 p) ha hm_eq k
          simpa only [Int.cast_abs, Int.cast_natCast] using hb_pow
        · have hb1 : |((g p).coeff k : ℝ)| ≤ 1 := by exact_mod_cast hb k
          have hle1 : (1 : ℝ) ≤ (q p : ℝ) + 1 := by
            have : (0 : ℝ) ≤ (q p : ℝ) := Nat.cast_nonneg _
            linarith
          exact hb1.trans (one_le_pow₀ hle1)
      exact hcoeff.trans (pow_le_pow_left₀ (by positivity) (add_one_le_rpow_seven_fourths (hq2 p)) k)
    · have hf : f p m = 0 := by
        change ofPowerSeries (q p) (g p) m = 0
        rw [ofPowerSeries_apply (hq1 p), Function.extend_apply' _ _ _ hm, Pi.zero_apply]
      rw [hf, Int.cast_zero, abs_zero]
      positivity
  have hev := tendsTo_eulerProduct_ofPowerSeries q g (fun p ↦ localPowerSeries_constantCoeff _) n
  obtain ⟨S, hval⟩ := hev.exists
  change (∏ p ∈ S, f p) n = W.LFunction n at hval
  rw [← hval]
  have hprod := large_product f z S (7 / 4 : ℝ) (fun p _ ↦ hpoint p) n
  have hz_le : ((∏ p ∈ S, z p) n : ℝ) ≤ 1 := by
    rcases prod_zeta_rat_spec S n with h0 | ⟨h1, _, _⟩
    · rw [show (∏ p ∈ S, z p) n = 0 from h0]
      norm_num
    · rw [show (∏ p ∈ S, z p) n = 1 from h1]
      norm_num
  exact hprod.trans (by simpa using mul_le_mul_of_nonneg_left hz_le (by positivity))

private lemma lSeriesSummable_rat_three (W : WeierstrassCurve ℚ) :
    LSeriesSummable (fun n : ℕ ↦ (W.LFunction n : ℂ)) 3 := by
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
  refine hsum.of_norm_bounded fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hre : (3 : ℂ).re = 3 := by norm_num
    rw [hre, Complex.norm_intCast]
    calc |(W.LFunction n : ℝ)| / (n : ℝ) ^ (3 : ℝ)
        ≤ (n : ℝ) ^ (7 / 4 : ℝ) / (n : ℝ) ^ (3 : ℝ) := by
          gcongr
          exact LFunction_rat_bound W n
      _ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          rw [← Real.rpow_sub hn_pos, show (7 / 4 : ℝ) - 3 = -(5 / 4 : ℝ) by norm_num,
            Real.rpow_neg hn_pos.le]

end RatLSeriesAtThree

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H1_R1.H2 := by
  intro A B _ _ _
  exact RatLSeriesAtThree.lSeriesSummable_rat_three _
