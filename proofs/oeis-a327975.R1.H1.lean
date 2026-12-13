import OMAReductions.R_oeis_a327975_R1

-- Step oeis-a327975.R1.H1: hypothesis H1 of reduction oeis-a327975.R1
-- Credit: @granaria
-- H1 := ∀ n : ℕ, 2 ≤ arithDeriv n → 4*n ≤ arithDeriv n ^ 2

open OMA.S_oeis_a327975 in
theorem OMA.solution : OMA.R_oeis_a327975_R1.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [arithDeriv] at hn
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp [arithDeriv] at hn
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩
  have hpe1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpdvd
  by_cases hpe2 : 2 ≤ n.factorization p
  · have hp2dvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr hpe2
    obtain ⟨k, hk⟩ := hp2dvd
    have hdiv : n / p = p * k := by
      rw [hk, sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hsum : (n / p) * n.factorization p ≤ arithDeriv n :=
      Finset.single_le_sum (f := fun q => (n / q) * n.factorization q)
        (fun _ _ => Nat.zero_le _) hp_mem
    have hmul : 2 * (p * k) ≤ arithDeriv n := by
      calc 2 * (p * k) = (n / p) * 2 := by rw [hdiv]; ring
        _ ≤ (n / p) * n.factorization p := Nat.mul_le_mul_left _ hpe2
        _ ≤ arithDeriv n := hsum
    have h1 : 4 * n ≤ (2 * (p * k)) ^ 2 := by
      have hk2 : k ≤ k * k := Nat.le_mul_self k
      have h4 : 4 * (p ^ 2 * k) ≤ 4 * (p ^ 2 * (k * k)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (p ^ 2) hk2)
      rw [hk]
      calc 4 * (p ^ 2 * k) ≤ 4 * (p ^ 2 * (k * k)) := h4
        _ = (2 * (p * k)) ^ 2 := by ring
    exact h1.trans (Nat.pow_le_pow_left hmul 2)
  · have hndiv_ne1 : n / p ≠ 1 := by
      intro hdiv1
      have hnp : n = p := by
        have := Nat.mul_div_cancel' hpdvd
        rw [hdiv1, mul_one] at this
        exact this.symm
      rw [hnp] at hn
      have hval : arithDeriv p = 1 := by
        simp [arithDeriv, hp.primeFactors, Nat.div_self hp.pos, hp.factorization]
      omega
    set q := (n / p).minFac
    have hq : q.Prime := Nat.minFac_prime hndiv_ne1
    have hqdvd_div : q ∣ n / p := Nat.minFac_dvd (n / p)
    have hpqdvd : p * q ∣ n := by
      rw [← Nat.mul_div_cancel' hpdvd]
      exact Nat.mul_dvd_mul_left p hqdvd_div
    have hpq_ne : p ≠ q := by
      intro hpq
      rw [← hpq, ← sq] at hpqdvd
      exact hpe2 ((hp.pow_dvd_iff_le_factorization hn0).mp hpqdvd)
    have hqdvd : q ∣ n := dvd_trans (dvd_mul_left q p) hpqdvd
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hn0⟩
    have hqe1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn0).mp hqdvd
    obtain ⟨k, hk⟩ := hpqdvd
    have hdivp : n / p = q * k := by
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hdivq : n / q = p * k := by
      have hk' : n = q * (p * k) := by rw [hk]; ring
      rw [hk', Nat.mul_div_cancel_left _ hq.pos]
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : (n / p) * n.factorization p + (n / q) * n.factorization q ≤ arithDeriv n := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => (n / r) * n.factorization r)
        hsub (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair hpq_ne] at this
    have hadd : q * k + p * k ≤ arithDeriv n := by
      have h1 : q * k ≤ (n / p) * n.factorization p := by
        rw [hdivp]
        exact Nat.le_mul_of_pos_right _ hpe1
      have h2 : p * k ≤ (n / q) * n.factorization q := by
        rw [hdivq]
        exact Nat.le_mul_of_pos_right _ hqe1
      omega
    have hsq : 4 * n ≤ (q * k + p * k) ^ 2 := by
      have hk2 : k ≤ k * k := Nat.le_mul_self k
      have h4 : 4 * (p * q * k) ≤ 4 * (p * q * (k * k)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (p * q) hk2)
      have h5 : 4 * ((q * k) * (p * k)) ≤ (q * k + p * k) ^ 2 := by
        zify
        nlinarith [sq_nonneg ((q * k : ℤ) - p * k)]
      rw [hk]
      calc 4 * (p * q * k) ≤ 4 * (p * q * (k * k)) := h4
        _ = 4 * ((q * k) * (p * k)) := by ring
        _ ≤ (q * k + p * k) ^ 2 := h5
    exact hsq.trans (Nat.pow_le_pow_left hadd 2)
