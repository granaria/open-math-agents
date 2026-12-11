import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H1.R1
-- Credit: @granaria

namespace RatLSeriesThree

open Filter Topology Complex Polynomial WeierstrassCurve ArithmeticFunction IsDedekindDomain
  NumberField Ideal

private lemma residueField_card_eq_absNorm {K : Type*} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) = absNorm p.asIdeal := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
    (IsLocalRing.residue (p.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (p.adicCompletionIntegers K))
  have hker : RingHom.ker φ = p.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, RingHom.comp_apply, φ]
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
      HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    exact not_not
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hmem_nhds : {z : p.adicCompletion K | Valued.v (z - x.1) < 1} ∈ 𝓝 x.1 :=
      Valued.mem_nhds.mpr ⟨1, fun z hz ↦ by
        change Valued.v (z - x.1) < 1
        exact Valued.v.restrict_lt_one_iff.mp hz⟩
    obtain ⟨z, hz_ball, ⟨k, rfl⟩⟩ :=
      mem_closure_iff_nhds.mp (p.denseRange_algebraMap (K := K) x.1) _ hmem_nhds
    have hnorm_lt : Valued.v (algebraMap K (p.adicCompletion K) k - x.1) < 1 := hz_ball
    have hval_k : p.valuation K k ≤ 1 := by
      rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := p) k]
      change Valued.v (algebraMap K (p.adicCompletion K) k) ≤ 1
      have hadd : algebraMap K (p.adicCompletion K) k =
          (algebraMap K (p.adicCompletion K) k - x.1) + x.1 := by ring
      rw [hadd]
      exact (Valuation.map_add_le_max' _ _ _).trans
        (max_le hnorm_lt.le ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K p).mp x.2))
    obtain ⟨n, d, hnd⟩ := p.exists_primeCompl_mul_eq_of_integer k hval_k
    have hd_not_mem : d.1 ∉ p.asIdeal := d.2
    have hsup : Ideal.span {d.1} ⊔ p.asIdeal = ⊤ := by
      by_contra hne
      have heq := p.isMaximal.eq_of_le hne le_sup_right
      have hmem : d.1 ∈ Ideal.span {d.1} ⊔ p.asIdeal :=
        (le_sup_left : Ideal.span {d.1} ≤ Ideal.span {d.1} ⊔ p.asIdeal)
          (Ideal.subset_span (Set.mem_singleton d.1))
      rw [← heq] at hmem
      exact hd_not_mem hmem
    have h1mem : (1 : 𝓞 K) ∈ Ideal.span {d.1} ⊔ p.asIdeal := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨u, hu, m, hm, hum⟩ := h1mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    use n * c
    have hdiff_lt : Valued.v
        (algebraMap (𝓞 K) (p.adicCompletion K) (n * c) - x.1) < 1 := by
      have hsplit : algebraMap (𝓞 K) (p.adicCompletion K) (n * c) - x.1 =
          (algebraMap (𝓞 K) (p.adicCompletion K) (n * c) - algebraMap K (p.adicCompletion K) k) +
          (algebraMap K (p.adicCompletion K) k - x.1) := by ring
      rw [hsplit]
      refine (Valuation.map_add_le_max' _ _ _).trans_lt (max_lt ?_ hnorm_lt)
      have heq_alg : algebraMap (𝓞 K) (p.adicCompletion K) (n * c) -
          algebraMap K (p.adicCompletion K) k =
          -(algebraMap K (p.adicCompletion K) k * algebraMap (𝓞 K) (p.adicCompletion K) m) := by
        have h1 : algebraMap K (p.adicCompletion K) k *
            algebraMap (𝓞 K) (p.adicCompletion K) d.1 =
            algebraMap (𝓞 K) (p.adicCompletion K) n := by
          have := congrArg (algebraMap K (p.adicCompletion K)) hnd
          simpa only [map_mul, ← IsScalarTower.algebraMap_apply] using this
        have h2 : algebraMap (𝓞 K) (p.adicCompletion K) (d.1 * c) +
            algebraMap (𝓞 K) (p.adicCompletion K) m = 1 := by
          rw [← map_add, hum, map_one]
        rw [map_mul, ← h1, mul_assoc, ← map_mul]
        linear_combination algebraMap K (p.adicCompletion K) k * h2
      have hvk : Valued.v (algebraMap K (p.adicCompletion K) k) = p.valuation K k :=
        p.valuedAdicCompletion_eq_valuation' k
      have hvm : Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) m) = p.intValuation m := by
        rw [IsScalarTower.algebraMap_apply (𝓞 K) K]
        exact (p.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 K) K m)).trans
          (p.valuation_of_algebraMap m)
      change Valued.v (algebraMap (𝓞 K) (p.adicCompletion K) (n * c) -
          algebraMap K (p.adicCompletion K) k) < 1
      rw [heq_alg, Valuation.map_neg, map_mul, hvk, hvm]
      have hm_lt : p.intValuation m < 1 := (p.intValuation_lt_one_iff_mem m).mpr hm
      exact (mul_le_of_le_one_left zero_le hval_k).trans_lt hm_lt
    have hmem_max : algebraMap (𝓞 K) (p.adicCompletionIntegers K) (n * c) - x ∈
        IsLocalRing.maximalIdeal (p.adicCompletionIntegers K) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      exact ne_of_lt hdiff_lt
    have hzero : IsLocalRing.residue (p.adicCompletionIntegers K)
        (algebraMap (𝓞 K) (p.adicCompletionIntegers K) (n * c) - x) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr hmem_max
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  let e : (𝓞 K ⧸ p.asIdeal) ≃+* IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [← Nat.card_congr e.toEquiv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

private lemma point_card_bounds {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let S (x : F) : Finset F := Finset.univ.filter (fun y ↦ W.Equation x y)
  have hS_le : ∀ x : F, (S x).card ≤ 2 := by
    intro x
    by_contra hgt
    have h3 : 2 < (S x).card := Nat.lt_of_not_ge hgt
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (S x).card)
    have hcard1 : 1 < ((S x).erase y₁).card := by
      rw [Finset.card_erase_of_mem hy₁]; omega
    obtain ⟨y₂, hy₂, y₃, hy₃, h23⟩ := Finset.one_lt_card.mp hcard1
    have h12 : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
    have h13 : y₃ ≠ y₁ := (Finset.mem_erase.mp hy₃).1
    have heq₁ : W.Equation x y₁ := (Finset.mem_filter.mp hy₁).2
    have heq₂ : W.Equation x y₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hy₂).2).2
    have heq₃ : W.Equation x y₃ := (Finset.mem_filter.mp (Finset.mem_erase.mp hy₃).2).2
    rw [WeierstrassCurve.Affine.equation_iff] at heq₁ heq₂ heq₃
    have hprod2 : (y₂ - y₁) * (y₂ + y₁ + W.a₁ * x + W.a₃) = 0 := by
      linear_combination heq₂ - heq₁
    have hprod3 : (y₃ - y₁) * (y₃ + y₁ + W.a₁ * x + W.a₃) = 0 := by
      linear_combination heq₃ - heq₁
    have hsum2 : y₂ + y₁ + W.a₁ * x + W.a₃ = 0 :=
      (mul_eq_zero.mp hprod2).resolve_left (sub_ne_zero.mpr h12)
    have hsum3 : y₃ + y₁ + W.a₁ * x + W.a₃ = 0 :=
      (mul_eq_zero.mp hprod3).resolve_left (sub_ne_zero.mpr h13)
    exact h23 (by linear_combination hsum2 - hsum3)
  let f : W.Point → Option (Σ x : F, {y : F // y ∈ S x})
    | .zero => none
    | .some x y h => some ⟨x, ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h.1⟩⟩⟩
  have hf : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq, Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, hy⟩
      have hy' : y₁ = y₂ := by
        simpa using congrArg Subtype.val (eq_of_heq hy)
      subst hy'
      rfl
  let _ : Fintype W.Point := Fintype.ofInjective f hf
  constructor
  · rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨.zero⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc
      Fintype.card W.Point ≤ Fintype.card (Option (Σ x : F, {y : F // y ∈ S x})) :=
        Fintype.card_le_of_injective f hf
      _ = (∑ x : F, (S x).card) + 1 := by
        simp [Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]
      _ ≤ (∑ _x : F, 2) + 1 := by
        gcongr with x
        exact hS_le x
      _ = 2 * Fintype.card F + 1 := by
        simp [Finset.sum_const, mul_comm]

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

private lemma inv_quadratic_coeff_bound_tight {a q : ℤ} {g : PowerSeries ℤ}
    (hq : 2 ≤ q) (ha : |a| ≤ q)
    (hmul : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    ∀ k : ℕ, |(g.coeff k : ℝ)| ≤ (Real.sqrt (q : ℝ) ^ 3) ^ k := by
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
  set s : ℝ := Real.sqrt (q : ℝ)
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs2 : s ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
  have hs_ge1 : (1 : ℝ) ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have haR : |(a : ℝ)| ≤ (q : ℝ) := by exact_mod_cast ha
  have hstep_ineq : s ^ 5 + s ^ 2 ≤ s ^ 6 := by
    have h6 : s ^ 6 = (q : ℝ) ^ 3 := by
      calc s ^ 6 = (s ^ 2) ^ 3 := by ring
        _ = (q : ℝ) ^ 3 := by rw [hs2]
    have hdiff : 0 ≤ s ^ 6 - s ^ 2 := by
      rw [h6, hs2]
      have hfac : (q : ℝ) ^ 3 - (q : ℝ) = (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) + 1) := by ring
      rw [hfac]
      have : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
      positivity
    have hsq : (s ^ 5) ^ 2 ≤ (s ^ 6 - s ^ 2) ^ 2 := by
      have h1 : (s ^ 5) ^ 2 = (q : ℝ) ^ 5 := by
        calc (s ^ 5) ^ 2 = (s ^ 2) ^ 5 := by ring
          _ = (q : ℝ) ^ 5 := by rw [hs2]
      have h2 : (s ^ 6 - s ^ 2) ^ 2 = ((q : ℝ) ^ 3 - (q : ℝ)) ^ 2 := by
        rw [h6, hs2]
      rw [h1, h2]
      have hpoly : ((q : ℝ) ^ 3 - (q : ℝ)) ^ 2 - (q : ℝ) ^ 5 =
          (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * ((q : ℝ) - 2) * ((q : ℝ) + 1) + 1) := by ring
      have hnonneg : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * ((q : ℝ) - 2) * ((q : ℝ) + 1) + 1) := by
        have : 0 ≤ (q : ℝ) - 2 := by linarith
        positivity
      linarith
    nlinarith [sq_nonneg (s ^ 5), sq_nonneg (s ^ 6 - s ^ 2)]
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    have h0 := hrec 0
    simp only [↓reduceIte, sub_zero, show (0 : ℕ) < 2 by omega, add_zero] at h0
    rw [h0, pow_zero]
    norm_num
  | one =>
    have h0 := hrec 0
    have h1 := hrec 1
    simp only [↓reduceIte, sub_zero, show (0 : ℕ) < 2 by omega, add_zero] at h0
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, show (1 : ℕ) < 2 by omega, add_zero, h0,
      mul_one] at h1
    have hg1 : g.coeff 1 = a := by linarith
    rw [hg1, pow_one]
    have hq_le : (q : ℝ) ≤ s ^ 3 := by nlinarith
    exact haR.trans hq_le
  | more m hm0 hm1 =>
    have hm2 := hrec (m + 2)
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel_right, show ¬(m + 2 < 2) by omega] at hm2
    have hstep : g.coeff (m + 2) = a * g.coeff (m + 1) - q * g.coeff m := by
      have : m + 2 - 1 = m + 1 := by omega
      rw [this] at hm2
      linarith
    rw [hstep]
    push_cast
    have hs3_pos : (0 : ℝ) ≤ (s ^ 3) ^ m := by positivity
    calc
      |(a : ℝ) * (g.coeff (m + 1) : ℝ) - (q : ℝ) * (g.coeff m : ℝ)|
          ≤ |(a : ℝ) * (g.coeff (m + 1) : ℝ)| + |(q : ℝ) * (g.coeff m : ℝ)| := abs_sub _ _
      _ = |(a : ℝ)| * |(g.coeff (m + 1) : ℝ)| + |(q : ℝ)| * |(g.coeff m : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (q : ℝ) * (s ^ 3) ^ (m + 1) + (q : ℝ) * (s ^ 3) ^ m := by
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ))]
          gcongr
      _ = (s ^ 5 + s ^ 2) * (s ^ 3) ^ m := by
          rw [← hs2]
          ring
      _ ≤ s ^ 6 * (s ^ 3) ^ m := mul_le_mul_of_nonneg_right hstep_ineq hs3_pos
      _ = (s ^ 3) ^ (m + 2) := by ring

private lemma localPowerSeries_coeff_bound_tight {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∀ k : ℕ, |((W.localPowerSeries R).coeff k : ℝ)| ≤
      (Real.sqrt (Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ 3) ^ k := by
  classical
  have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  set q : ℕ := Nat.card (IsLocalRing.ResidueField R)
  have hq2 : (2 : ℤ) ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    exact one_le_pow₀ this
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
  · obtain ⟨hpt_lo, hpt_hi⟩ := point_card_bounds (W'.reduction R).toAffine
    have hpt_loZ : (1 : ℤ) ≤ (Nat.card (W'.reduction R).toAffine.Point : ℤ) := by
      exact_mod_cast hpt_lo
    have hpt_hiZ : (Nat.card (W'.reduction R).toAffine.Point : ℤ) ≤ 2 * (q : ℤ) + 1 := by
      exact_mod_cast hpt_hi
    have ha : |a| ≤ (q : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    have hcoe : ((1 - C a * X + C (q : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C (q : ℤ) * PowerSeries.X ^ 2 := by
      simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    rw [hcoe] at hmul
    simpa only [Int.cast_natCast] using inv_quadratic_coeff_bound_tight hq2 ha hmul
  · intro k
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
    rw [hrec k, Int.cast_one, abs_one]
    exact one_le_pow₀ hs_ge1
  · intro k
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
    have : |((W.localPowerSeries R).coeff k : ℝ)| = 1 := by exact_mod_cast hrec k
    rw [this]
    exact one_le_pow₀ hs_ge1
  · simp only [Polynomial.coe_one, one_mul] at hmul
    intro k
    rw [hmul, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk; simp
    · simp only [Int.cast_zero, abs_zero]; positivity

private lemma northcott_absNorm_heightOneSpectrum {K : Type*} [Field K] [NumberField K] :
    Northcott (fun p : HeightOneSpectrum (𝓞 K) ↦ absNorm p.asIdeal) := by
  refine ⟨fun B ↦ ?_⟩
  have hfin : {I : Ideal (𝓞 K) | absNorm I ≤ B}.Finite :=
    Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) B
  exact hfin.preimage HeightOneSpectrum.asIdeal_injective.injOn

private lemma ncard_biUnion_finset_of_disjoint {α β : Type*} [DecidableEq α]
    (s : Finset α) (T : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint T)
    (hfin : ∀ a ∈ s, (T a).Finite) :
    (⋃ a ∈ s, T a).ncard = ∑ a ∈ s, (T a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hset : (⋃ b ∈ insert a s, T b) = T a ∪ ⋃ b ∈ s, T b := by
      ext x; simp
    rw [hset]
    have hdisj_s : (s : Set α).PairwiseDisjoint T :=
      hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    have hfin_s : ∀ b ∈ s, (T b).Finite := fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    have hfin_u : (⋃ b ∈ s, T b).Finite := s.finite_toSet.biUnion hfin_s
    have hdisj_au : Disjoint (T a) (⋃ b ∈ s, T b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    rw [Set.ncard_union_eq hdisj_au (hfin a (Finset.mem_insert_self a s)) hfin_u,
      ih hdisj_s hfin_s]

private lemma card_smooth_ideals_le {K : Type*} [Field K] [NumberField K]
    (s : Finset (HeightOneSpectrum (𝓞 K))) :
    let ζ (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℕ :=
      ArithmeticFunction.ofPowerSeries (absNorm p.asIdeal) (PowerSeries.mk fun _ ↦ (1 : ℕ))
    ∀ m : ℕ, m ≠ 0 →
      (∏ p ∈ s, ζ p) m ≤
        ({I : Ideal (𝓞 K) | absNorm I = m ∧ ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ I → p ∈ s}).ncard := by
  classical
  intro ζ
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty]
    by_cases h1 : m = 1
    · subst h1
      simp only [ArithmeticFunction.one_apply, ↓reduceIte]
      have hmem : (⊤ : Ideal (𝓞 K)) ∈
          {I : Ideal (𝓞 K) | absNorm I = 1 ∧ ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ I → p ∈ (∅ : Finset _)} := by
        refine ⟨Ideal.absNorm_top, fun p hp ↦ ?_⟩
        exact absurd (top_le_iff.mp (Ideal.le_of_dvd hp)) p.isPrime.ne_top
      have hfin : ({I : Ideal (𝓞 K) | absNorm I = 1 ∧
          ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ I → p ∈ (∅ : Finset _)}).Finite :=
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) 1).subset fun _ h ↦ h.1
      exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨⊤, hmem⟩)
    · rw [ArithmeticFunction.one_apply_ne h1]
      exact Nat.zero_le _
  | @insert p s hp ih =>
    intro m hm
    rw [Finset.prod_insert hp, ArithmeticFunction.mul_apply]
    let S_new := {I : Ideal (𝓞 K) | absNorm I = m ∧
      ∀ r : HeightOneSpectrum (𝓞 K), r.asIdeal ∣ I → r ∈ insert p s}
    have hfin_new : S_new.Finite :=
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) m).subset fun _ h ↦ h.1
    let T (d : ℕ × ℕ) : Set (Ideal (𝓞 K)) :=
      if hd : d ∈ m.divisorsAntidiagonal ∧ ∃ k : ℕ, absNorm p.asIdeal ^ k = d.1 then
        let k := hd.2.choose
        (fun I : Ideal (𝓞 K) ↦ p.asIdeal ^ k * I) ''
          {I : Ideal (𝓞 K) | absNorm I = d.2 ∧ ∀ r : HeightOneSpectrum (𝓞 K), r.asIdeal ∣ I → r ∈ s}
      else ∅
    have hqp : 1 < absNorm p.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm p
    have hterm : ∀ d ∈ m.divisorsAntidiagonal,
        ζ p d.1 * (∏ r ∈ s, ζ r) d.2 ≤ (T d).ncard := by
      intro d hd
      by_cases hex : ∃ k : ℕ, absNorm p.asIdeal ^ k = d.1
      · have hk_spec : absNorm p.asIdeal ^ hex.choose = d.1 := hex.choose_spec
        have hζp : ζ p d.1 = 1 := by
          rw [← hk_spec, ArithmeticFunction.ofPowerSeries_apply_pow hqp, PowerSeries.coeff_mk]
        rw [hζp, one_mul]
        have hd2 : d.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hd).1 |> fun hmul ↦
          right_ne_zero_of_mul (hmul.symm ▸ hm)
        have hih := ih d.2 hd2
        have hTd : T d = (fun I : Ideal (𝓞 K) ↦ p.asIdeal ^ hex.choose * I) ''
            {I : Ideal (𝓞 K) | absNorm I = d.2 ∧ ∀ r : HeightOneSpectrum (𝓞 K), r.asIdeal ∣ I → r ∈ s} := by
          simp only [T, hd, hex, and_self, ↓reduceDIte]
        rw [hTd]
        have hinj : Function.Injective (fun I : Ideal (𝓞 K) ↦ p.asIdeal ^ hex.choose * I) := by
          intro I₁ I₂ h
          exact mul_left_cancel₀ (pow_ne_zero _ p.ne_bot) h
        rw [Set.ncard_image_of_injective _ hinj]
        exact hih
      · have hζp : ζ p d.1 = 0 := by
          rw [ArithmeticFunction.ofPowerSeries_apply hqp, Function.extend_apply' _ _ _ hex, Pi.zero_apply]
        rw [hζp, zero_mul]
        exact Nat.zero_le _
    have hsub : ∀ d ∈ m.divisorsAntidiagonal, T d ⊆ S_new := by
      intro d hd I hI
      by_cases hex : ∃ k : ℕ, absNorm p.asIdeal ^ k = d.1
      · simp only [T, hd, hex, and_self, ↓reduceDIte, Set.mem_image] at hI
        obtain ⟨J, ⟨hJnorm, hJsmooth⟩, rfl⟩ := hI
        set k := hex.choose
        have hk : absNorm p.asIdeal ^ k = d.1 := hex.choose_spec
        refine ⟨?_, ?_⟩
        · rw [map_mul, map_pow, hk, hJnorm, (Nat.mem_divisorsAntidiagonal.mp hd).1]
        · intro r hr
          rcases (Ideal.prime_of_isPrime r.ne_bot r.isPrime).dvd_or_dvd hr with h1 | h2
          · have hpr : r.asIdeal ∣ p.asIdeal :=
              (Ideal.prime_of_isPrime r.ne_bot r.isPrime).dvd_of_dvd_pow h1
            have heq : r = p := HeightOneSpectrum.ext
              (p.isMaximal.eq_of_le r.isPrime.ne_top (Ideal.le_of_dvd hpr)).symm
            rw [heq]
            exact Finset.mem_insert_self p s
          · exact Finset.mem_insert_of_mem (hJsmooth r h2)
      · simp [T, hex] at hI
    have hdisj : (m.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint T := by
      intro d₁ hd₁ d₂ hd₂ hne
      change Disjoint (T d₁) (T d₂)
      rw [Set.disjoint_left]
      intro I hI₁ hI₂
      by_cases hex₁ : ∃ k : ℕ, absNorm p.asIdeal ^ k = d₁.1
      · by_cases hex₂ : ∃ k : ℕ, absNorm p.asIdeal ^ k = d₂.1
        · simp only [T, Finset.mem_coe.mp hd₁, hex₁, and_self, ↓reduceDIte, Set.mem_image] at hI₁
          simp only [T, Finset.mem_coe.mp hd₂, hex₂, and_self, ↓reduceDIte, Set.mem_image] at hI₂
          obtain ⟨J₁, ⟨hJ₁n, hJ₁s⟩, hEq₁⟩ := hI₁
          obtain ⟨J₂, ⟨hJ₂n, hJ₂s⟩, hEq₂⟩ := hI₂
          set k₁ := hex₁.choose
          set k₂ := hex₂.choose
          have hk₁ : absNorm p.asIdeal ^ k₁ = d₁.1 := hex₁.choose_spec
          have hk₂ : absNorm p.asIdeal ^ k₂ = d₂.1 := hex₂.choose_spec
          have hEq : p.asIdeal ^ k₁ * J₁ = p.asIdeal ^ k₂ * J₂ := hEq₁.trans hEq₂.symm
          have hnot₁ : ¬ p.asIdeal ∣ J₁ := fun hdvd ↦ hp (hJ₁s p hdvd)
          have hnot₂ : ¬ p.asIdeal ∣ J₂ := fun hdvd ↦ hp (hJ₂s p hdvd)
          have hk_eq : k₁ = k₂ := by
            by_contra hk_ne
            rcases lt_or_gt_of_ne hk_ne with hlt | hgt
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hlt
              have hEq' : p.asIdeal ^ k₁ * J₁ = p.asIdeal ^ k₁ * (p.asIdeal ^ (t + 1) * J₂) := by
                rw [hEq, ht, Nat.add_assoc, pow_add, mul_assoc]
              have hcancel := mul_left_cancel₀ (pow_ne_zero k₁ p.ne_bot) hEq'
              exact hnot₁ ⟨p.asIdeal ^ t * J₂, by rw [hcancel, pow_succ', mul_assoc]⟩
            · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hgt
              have hEq' : p.asIdeal ^ k₂ * (p.asIdeal ^ (t + 1) * J₁) = p.asIdeal ^ k₂ * J₂ := by
                rw [← mul_assoc, ← pow_add, ← Nat.add_assoc, ← ht, hEq]
              have hcancel := mul_left_cancel₀ (pow_ne_zero k₂ p.ne_bot) hEq'
              exact hnot₂ ⟨p.asIdeal ^ t * J₁, by rw [← hcancel, pow_succ', mul_assoc]⟩
          have hd1_eq : d₁.1 = d₂.1 := by rw [← hk₁, ← hk₂, hk_eq]
          have hd1_ne : d₁.1 ≠ 0 := by rw [← hk₁]; positivity
          have hd2_eq : d₁.2 = d₂.2 := by
            have h1 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_coe.mp hd₁)).1
            have h2 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_coe.mp hd₂)).1
            rw [hd1_eq] at h1
            exact mul_left_cancel₀ (hd1_eq ▸ hd1_ne) (h1.trans h2.symm)
          exact hne (Prod.ext hd1_eq hd2_eq)
        · simp [T, hex₂] at hI₂
      · simp [T, hex₁] at hI₁
    calc
      ∑ d ∈ m.divisorsAntidiagonal, ζ p d.1 * (∏ r ∈ s, ζ r) d.2
          ≤ ∑ d ∈ m.divisorsAntidiagonal, (T d).ncard := Finset.sum_le_sum hterm
      _ = (⋃ d ∈ m.divisorsAntidiagonal, T d).ncard :=
          (ncard_biUnion_finset_of_disjoint m.divisorsAntidiagonal T hdisj
            (fun d hd ↦ hfin_new.subset (hsub d hd))).symm
      _ ≤ S_new.ncard := Set.ncard_le_ncard (Set.iUnion₂_subset hsub) hfin_new

private lemma sqrt_pow_nat (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

private lemma LFunction_abs_le_sqrt_cube {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) :
    ∀ n : ℕ, n ≠ 0 →
      (|E.LFunction n| : ℝ) ≤
        Real.sqrt (n : ℝ) ^ 3 * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := by
  classical
  let q (p : HeightOneSpectrum (𝓞 K)) := Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))
  have hq : ∀ p, q p = absNorm p.asIdeal := residueField_card_eq_absNorm
  have : Northcott q := (funext hq) ▸ northcott_absNorm_heightOneSpectrum
  let f (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℤ :=
    (E.baseChange (p.adicCompletion K)).localEulerFactor (p.adicCompletionIntegers K)
  let ζ (p : HeightOneSpectrum (𝓞 K)) : ArithmeticFunction ℕ :=
    ArithmeticFunction.ofPowerSeries (absNorm p.asIdeal) (PowerSeries.mk fun _ ↦ (1 : ℕ))
  have hconst : ∀ p : HeightOneSpectrum (𝓞 K),
      ((E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K)).constantCoeff = 1 :=
    fun p ↦ localPowerSeries_constantCoeff _
  have hpoint : ∀ p : HeightOneSpectrum (𝓞 K), ∀ m : ℕ,
      (|f p m| : ℝ) ≤ Real.sqrt (m : ℝ) ^ 3 * (ζ p m : ℝ) := by
    intro p m
    have hqp : 1 < absNorm p.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm p
    have hqp' : 1 < q p := (hq p).symm ▸ hqp
    by_cases hex : ∃ k : ℕ, absNorm p.asIdeal ^ k = m
    · obtain ⟨k, rfl⟩ := hex
      have hζm : ζ p (absNorm p.asIdeal ^ k) = 1 := by
        rw [ArithmeticFunction.ofPowerSeries_apply_pow hqp, PowerSeries.coeff_mk]
      have hfm : f p (absNorm p.asIdeal ^ k) =
          ((E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K)).coeff k := by
        change ArithmeticFunction.ofPowerSeries (q p) _ (absNorm p.asIdeal ^ k) = _
        rw [← hq p, ArithmeticFunction.ofPowerSeries_apply_pow hqp']
      rw [hfm, hζm, Nat.cast_one, mul_one]
      have hb := localPowerSeries_coeff_bound_tight (E.baseChange (p.adicCompletion K)) hqp' k
      rw [residueField_card_eq_absNorm p] at hb
      have hsq : (Real.sqrt (absNorm p.asIdeal : ℝ) ^ 3) ^ k =
          Real.sqrt ((absNorm p.asIdeal ^ k : ℕ) : ℝ) ^ 3 := by
        rw [Nat.cast_pow, sqrt_pow_nat _ (Nat.cast_nonneg _), ← pow_mul, ← pow_mul, mul_comm]
      rw [← hsq]
      exact_mod_cast hb
    · have hfm : f p m = 0 := by
        change ArithmeticFunction.ofPowerSeries (q p) _ m = 0
        rw [ArithmeticFunction.ofPowerSeries_apply hqp', Function.extend_apply', Pi.zero_apply]
        simpa only [hq p] using hex
      rw [hfm, Int.cast_zero, abs_zero]
      positivity
  have hprod : ∀ s : Finset (HeightOneSpectrum (𝓞 K)), ∀ m : ℕ,
      (|(∏ p ∈ s, f p) m| : ℝ) ≤ Real.sqrt (m : ℝ) ^ 3 * ((∏ p ∈ s, ζ p) m : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.prod_empty, Finset.prod_empty]
      by_cases h1 : m = 1
      · subst h1; simp
      · simp [ArithmeticFunction.one_apply_ne h1]
    | @insert p s hp ih =>
      intro m
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ArithmeticFunction.mul_apply,
        ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.mul_sum]
      have habs : (|((∑ d ∈ m.divisorsAntidiagonal, f p d.1 * (∏ r ∈ s, f r) d.2 : ℤ) : ℝ)|) ≤
          ∑ d ∈ m.divisorsAntidiagonal, (|f p d.1| : ℝ) * (|(∏ r ∈ s, f r) d.2| : ℝ) := by
        have h1 : |∑ d ∈ m.divisorsAntidiagonal, f p d.1 * (∏ r ∈ s, f r) d.2| ≤
            ∑ d ∈ m.divisorsAntidiagonal, |f p d.1| * |(∏ r ∈ s, f r) d.2| := by
          calc
            |∑ d ∈ m.divisorsAntidiagonal, f p d.1 * (∏ r ∈ s, f r) d.2|
                ≤ ∑ d ∈ m.divisorsAntidiagonal, |f p d.1 * (∏ r ∈ s, f r) d.2| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ d ∈ m.divisorsAntidiagonal, |f p d.1| * |(∏ r ∈ s, f r) d.2| := by
                  simp_rw [abs_mul]
        exact_mod_cast h1
      calc
        (|((∑ d ∈ m.divisorsAntidiagonal, f p d.1 * (∏ r ∈ s, f r) d.2 : ℤ) : ℝ)|)
            ≤ ∑ d ∈ m.divisorsAntidiagonal, (|f p d.1| : ℝ) * (|(∏ r ∈ s, f r) d.2| : ℝ) := habs
        _ ≤ ∑ d ∈ m.divisorsAntidiagonal,
              (Real.sqrt (d.1 : ℝ) ^ 3 * (ζ p d.1 : ℝ)) *
              (Real.sqrt (d.2 : ℝ) ^ 3 * ((∏ r ∈ s, ζ r) d.2 : ℝ)) := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              gcongr
              · exact hpoint p d.1
              · exact ih d.2
        _ = ∑ d ∈ m.divisorsAntidiagonal,
              Real.sqrt (m : ℝ) ^ 3 * ((ζ p d.1 * (∏ r ∈ s, ζ r) d.2 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              have hdm : (d.1 : ℝ) * (d.2 : ℝ) = (m : ℝ) := by
                exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1
              have hsq : Real.sqrt (d.1 : ℝ) * Real.sqrt (d.2 : ℝ) = Real.sqrt (m : ℝ) := by
                rw [← Real.sqrt_mul (Nat.cast_nonneg _), hdm]
              push_cast
              calc
                Real.sqrt (d.1 : ℝ) ^ 3 * (ζ p d.1 : ℝ) *
                    (Real.sqrt (d.2 : ℝ) ^ 3 * ((∏ r ∈ s, ζ r) d.2 : ℝ))
                    = (Real.sqrt (d.1 : ℝ) * Real.sqrt (d.2 : ℝ)) ^ 3 *
                      ((ζ p d.1 : ℝ) * ((∏ r ∈ s, ζ r) d.2 : ℝ)) := by ring
                _ = Real.sqrt (m : ℝ) ^ 3 * ((ζ p d.1 : ℝ) * ((∏ r ∈ s, ζ r) d.2 : ℝ)) := by
                    rw [hsq]
  intro n hn
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q
    (fun p ↦ (E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K))
    hconst n
  obtain ⟨s, hs⟩ := hev.exists
  change (∏ p ∈ s, f p) n = E.LFunction n at hs
  rw [← hs]
  refine (hprod s n).trans ?_
  have hle1 := card_smooth_ideals_le s n hn
  have hle2 : ({I : Ideal (𝓞 K) | absNorm I = n ∧
      ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ I → p ∈ s}).ncard ≤
      ({I : Ideal (𝓞 K) | absNorm I = n}).ncard :=
    Set.ncard_le_ncard (fun _ h ↦ h.1) (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n)
  have hle : (∏ p ∈ s, ζ p) n ≤ Nat.card {I : Ideal (𝓞 K) // absNorm I = n} :=
    hle1.trans hle2
  have hleR : ((∏ p ∈ s, ζ p) n : ℝ) ≤ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) := by
    exact_mod_cast hle
  gcongr

private lemma card_ideals_le_linear (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ N} : ℝ) ≤ C * N := by
  have ht := NumberField.Ideal.tendsto_norm_le_div_atTop K
  set L : ℝ := (2 ^ NumberField.InfinitePlace.nrRealPlaces K *
      (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      NumberField.Units.regulator K * NumberField.classNumber K) /
      (NumberField.Units.torsionOrder K * Real.sqrt |NumberField.discr K|)
  have hev : ∀ᶠ s : ℝ in atTop,
      (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ s} : ℝ) / s < L + 1 :=
    ht.eventually (gt_mem_nhds (lt_add_one L))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  set N₀ : ℕ := max 1 (Nat.ceil M)
  let B : ℝ := (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ N₀} : ℝ)
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  refine ⟨max (L + 1) B, le_trans hB0 (le_max_right _ _), fun N hN ↦ ?_⟩
  by_cases hle : N ≤ N₀
  · have hsub : Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ N} ≤
        Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ N₀} := by
      have : Finite {I : Ideal (𝓞 K) // absNorm I ≤ N₀} :=
        (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N₀).to_subtype
      exact Nat.card_le_card_of_injective
        (f := fun x : {I : Ideal (𝓞 K) // absNorm I ≤ N} ↦
          (⟨x.1, x.2.trans hle⟩ : {I : Ideal (𝓞 K) // absNorm I ≤ N₀}))
        (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
    have hsubR : (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ N} : ℝ) ≤ B := by
      dsimp only [B]
      exact_mod_cast hsub
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hCge : B ≤ max (L + 1) B := le_max_right _ _
    have hC0 : 0 ≤ max (L + 1) B := hB0.trans hCge
    nlinarith
  · have hMle : M ≤ (N : ℝ) := by
      have : Nat.ceil M ≤ N := (le_max_right 1 (Nat.ceil M)).trans (le_of_not_ge hle)
      exact (Nat.le_ceil M).trans (by exact_mod_cast this)
    have hdiv := hM N hMle
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hsub : Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ N} ≤
        Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ (N : ℝ)} := by
      have : Finite {I : Ideal (𝓞 K) // absNorm I ≤ N} :=
        (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).to_subtype
      have : Finite {I : Ideal (𝓞 K) // absNorm I ≤ (N : ℝ)} :=
        Finite.of_injective
          (f := fun x : {I : Ideal (𝓞 K) // absNorm I ≤ (N : ℝ)} ↦
            (⟨x.1, by exact_mod_cast x.2⟩ : {I : Ideal (𝓞 K) // absNorm I ≤ N}))
          (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
      exact Nat.card_le_card_of_injective
        (fun x ↦ ⟨x.1, by exact_mod_cast x.2⟩)
        (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
    have hlt : (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ (N : ℝ)} : ℝ) < (L + 1) * N :=
      (div_lt_iff₀ hNpos).mp hdiv
    have hsubR : (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ N} : ℝ) ≤
        (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ (N : ℝ)} : ℝ) := by exact_mod_cast hsub
    exact (hsubR.trans hlt.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos.le)

private lemma sum_card_ideals_Ico_le {K : Type*} [Field K] [NumberField K] (a b : ℕ) :
    ∑ n ∈ Finset.Ico a b, Nat.card {I : Ideal (𝓞 K) // absNorm I = n} ≤
      Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ b} := by
  classical
  have : Finite {I : Ideal (𝓞 K) // absNorm I ≤ b} :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) b).to_subtype
  have hfin_n : ∀ n : ℕ, Finite {I : Ideal (𝓞 K) // absNorm I = n} := fun n ↦
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
  let _ : ∀ n : ℕ, Fintype {I : Ideal (𝓞 K) // absNorm I = n} := fun n ↦ Fintype.ofFinite _
  let _ : Fintype {I : Ideal (𝓞 K) // absNorm I ≤ b} := Fintype.ofFinite _
  let f : (Σ n : Finset.Ico a b, {I : Ideal (𝓞 K) // absNorm I = n.1}) →
      {I : Ideal (𝓞 K) // absNorm I ≤ b} :=
    fun x ↦ ⟨x.2.1, x.2.2.le.trans (Finset.mem_Ico.mp x.1.2).2.le⟩
  have hf : Function.Injective f := by
    intro x y h
    have hI : x.2.1 = y.2.1 := congrArg Subtype.val h
    have hn : x.1.1 = y.1.1 := by rw [← x.2.2, ← y.2.2, hI]
    rcases x with ⟨⟨nx, hnx⟩, ⟨Ix, hIx⟩⟩
    rcases y with ⟨⟨ny, hny⟩, ⟨Iy, hIy⟩⟩
    dsimp only at hI hn
    subst hn
    subst hI
    rfl
  have hcard : Fintype.card (Σ n : Finset.Ico a b, {I : Ideal (𝓞 K) // absNorm I = n.1}) ≤
      Fintype.card {I : Ideal (𝓞 K) // absNorm I ≤ b} :=
    Fintype.card_le_of_injective f hf
  rw [Nat.card_eq_fintype_card]
  have hsum : ∑ n ∈ Finset.Ico a b, Nat.card {I : Ideal (𝓞 K) // absNorm I = n} =
      Fintype.card (Σ n : Finset.Ico a b, {I : Ideal (𝓞 K) // absNorm I = n.1}) := by
    rw [Fintype.card_sigma, ← Finset.sum_attach (Finset.Ico a b)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Nat.card_eq_fintype_card]
  rw [hsum]
  exact hcard

private lemma summable_ideals_div_three_halves (K : Type*) [Field K] [NumberField K] :
    Summable (fun n : ℕ ↦
      (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := card_ideals_le_linear K
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hr_lt : r < 1 := by
    rw [inv_lt_one_iff₀]
    right
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hgeom : Summable (fun j : ℕ ↦ 2 * C * r ^ j) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (2 * C)
  refine summable_of_sum_range_le (c := ∑' j : ℕ, 2 * C * r ^ j) (fun n ↦ by positivity) fun N ↦ ?_
  have hsub : Finset.range N ⊆ insert 0 (Finset.biUnion (Finset.range N) (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1)))) := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 n, ?_, Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self (by omega) n⟩⟩
      rw [Finset.mem_range]
      exact (Nat.log_lt_self 2 hn0).trans (Finset.mem_range.mp hn)
  have h0_term : (Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} : ℝ) / ((0 : ℝ) * Real.sqrt (0 : ℝ)) = 0 := by
    simp
  calc
    ∑ n ∈ Finset.range N, (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ insert 0 (Finset.biUnion (Finset.range N) (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1)))),
            (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ n ∈ Finset.biUnion (Finset.range N) (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1))),
            (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          by_cases h0 : (0 : ℕ) ∈ Finset.biUnion (Finset.range N) (fun j ↦ Finset.Ico (2 ^ j) (2 ^ (j + 1)))
          · rw [Finset.insert_eq_of_mem h0]
          · rw [Finset.sum_insert h0, Nat.cast_zero, h0_term, zero_add]
    _ = ∑ j ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          refine Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ ?_
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro n hn₁ hn₂
          have h1 := Finset.mem_Ico.mp hn₁
          have h2 := Finset.mem_Ico.mp hn₂
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by omega) hlt
            omega
          · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by omega) hgt
            omega
    _ ≤ ∑ j ∈ Finset.range N, 2 * C * r ^ j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hden_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ j : ℕ) : ℝ) := by positivity
          calc
            ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
                (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
                ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
                    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) /
                      (((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) := by
                  refine Finset.sum_le_sum fun n hn ↦ ?_
                  have hle : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by
                    exact_mod_cast (Finset.mem_Ico.mp hn).1
                  have hden : ((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ j : ℕ) : ℝ) ≤
                      (n : ℝ) * Real.sqrt (n : ℝ) := by
                    gcongr
                  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden
            _ = (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
                    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ)) /
                  (((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) := by
                  rw [Finset.sum_div]
            _ ≤ (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ 2 ^ (j + 1)} : ℝ) /
                  (((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) := by
                  have hle : (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
                      (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ)) ≤
                      (Nat.card {I : Ideal (𝓞 K) // absNorm I ≤ 2 ^ (j + 1)} : ℝ) := by
                    exact_mod_cast sum_card_ideals_Ico_le (K := K) (2 ^ j) (2 ^ (j + 1))
                  exact div_le_div_of_nonneg_right hle hden_pos.le
            _ ≤ (C * ((2 ^ (j + 1) : ℕ) : ℝ)) /
                  (((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) := by
                  exact div_le_div_of_nonneg_right (hC (2 ^ (j + 1)) (Nat.one_le_pow _ _ (by omega))) hden_pos.le
            _ = 2 * C * r ^ j := by
                  dsimp only [r]
                  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sqrt_pow_nat 2 (by norm_num),
                    pow_succ, inv_pow]
                  have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
                  have hsj : Real.sqrt 2 ^ j ≠ 0 := pow_ne_zero j (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
                  field_simp [h2j, hsj]
    _ ≤ ∑' j : ℕ, 2 * C * r ^ j :=
          hgeom.sum_le_tsum (Finset.range N) fun j _ ↦ by positivity

theorem lSeriesSummable_three {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) :
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3 := by
  apply Summable.of_norm
  refine (summable_ideals_div_three_halves K).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn, Complex.norm_intCast]
    have hre : (3 : ℂ).re = 3 := by norm_num
    rw [hre, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hb := LFunction_abs_le_sqrt_cube E n hn
    calc
      (|E.LFunction n| : ℝ) / (n : ℝ) ^ 3
          ≤ (Real.sqrt (n : ℝ) ^ 3 * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ)) / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ = (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have h3 : (n : ℝ) ^ 3 = (Real.sqrt (n : ℝ) ^ 3) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          calc
            (n : ℝ) ^ 3 = (Real.sqrt (n : ℝ) ^ 2) * (n : ℝ) * (Real.sqrt (n : ℝ) ^ 2) := by
              rw [hsq2]; ring
            _ = (Real.sqrt (n : ℝ) ^ 3) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        rw [h3, mul_div_mul_left _ _ (pow_ne_zero 3 hsq_pos.ne')]

end RatLSeriesThree

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H1_R1.H2 := by
  intro A B _ _ _
  exact RatLSeriesThree.lSeriesSummable_three (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ)
