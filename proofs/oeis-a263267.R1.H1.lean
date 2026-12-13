import OMAReductions.R_oeis_a263267_R1

-- Step oeis-a263267.R1.H1: hypothesis H1 of reduction oeis-a263267.R1
-- Credit: @granaria
-- H1 := ∀ r m : ℕ, (r+1)^2 ≤ m → r^2 ≤ A049820 m

namespace OMA.P_oeis_a263267_R1_H1

open OMA.S_oeis_a263267

lemma card_divisors_le_two_sqrt {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ≤ 2 * Nat.sqrt m := by
  set s := Nat.sqrt m
  have hsub : m.divisors ⊆ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun d => m / d) := by
    intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm)
    by_cases hds : d ≤ s
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos, hds⟩)
    · apply Finset.mem_union_right
      have hqpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) hdpos
      have hdiv_inv : m / (m / d) = d :=
        Nat.div_eq_of_eq_mul_left hqpos (Nat.mul_div_cancel' hdvd).symm
      refine Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr ⟨hqpos, ?_⟩, hdiv_inv⟩
      by_contra hgt
      have h1 : s + 1 ≤ d := by omega
      have h2 : s + 1 ≤ m / d := by omega
      have hmul : (s + 1) * (s + 1) ≤ d * (m / d) := Nat.mul_le_mul h1 h2
      rw [Nat.mul_div_cancel' hdvd] at hmul
      have hlt : m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt m
      omega
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_le (Finset.Icc 1 s) ((Finset.Icc 1 s).image (fun d => m / d))
  have himg := Finset.card_image_le (s := Finset.Icc 1 s) (f := fun d => m / d)
  have hicc : (Finset.Icc 1 s).card = s := by simp
  omega

lemma card_divisors_sq_le {s : ℕ} (hs : 1 ≤ s) :
    (s * s).divisors.card ≤ 2 * s - 1 := by
  have hm : s * s ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hsub : (s * s).divisors ⊆
      Finset.Icc 1 s ∪ (Finset.Icc 1 (s - 1)).image (fun d => (s * s) / d) := by
    intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm)
    by_cases hds : d ≤ s
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos, hds⟩)
    · apply Finset.mem_union_right
      have hqpos : 0 < (s * s) / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) hdpos
      have hdiv_inv : (s * s) / ((s * s) / d) = d :=
        Nat.div_eq_of_eq_mul_left hqpos (Nat.mul_div_cancel' hdvd).symm
      refine Finset.mem_image.mpr ⟨(s * s) / d, Finset.mem_Icc.mpr ⟨hqpos, ?_⟩, hdiv_inv⟩
      by_contra hgt
      have h1 : s + 1 ≤ d := by omega
      have h2 : s ≤ (s * s) / d := by omega
      have hmul : (s + 1) * s ≤ d * ((s * s) / d) := Nat.mul_le_mul h1 h2
      rw [Nat.mul_div_cancel' hdvd] at hmul
      nlinarith
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_le (Finset.Icc 1 s)
    ((Finset.Icc 1 (s - 1)).image (fun d => (s * s) / d))
  have himg := Finset.card_image_le (s := Finset.Icc 1 (s - 1)) (f := fun d => (s * s) / d)
  have hicc1 : (Finset.Icc 1 s).card = s := by simp
  have hicc2 : (Finset.Icc 1 (s - 1)).card = s - 1 := by simp
  omega

end OMA.P_oeis_a263267_R1_H1

theorem OMA.solution : OMA.R_oeis_a263267_R1.H1 := by
  intro r m hm
  unfold OMA.S_oeis_a263267.A049820
  apply Nat.le_sub_of_add_le
  have hm0 : m ≠ 0 := by
    have : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow 2 (r + 1) (Nat.succ_pos r)
    omega
  set s := Nat.sqrt m
  have hs_ge : r + 1 ≤ s := Nat.le_sqrt.mpr (by simpa [sq] using hm)
  have hs_le : s * s ≤ m := Nat.sqrt_le m
  by_cases hseq : s = r + 1
  · by_cases hmeq : m = s * s
    · have hd := OMA.P_oeis_a263267_R1_H1.card_divisors_sq_le (s := s) (by omega)
      have hd' : (s * s).divisors.card ≤ 2 * r + 1 := by omega
      rw [hmeq]
      nlinarith
    · have hd := OMA.P_oeis_a263267_R1_H1.card_divisors_le_two_sqrt hm0
      have hstrict : s * s + 1 ≤ m := by omega
      nlinarith
  · have hd := OMA.P_oeis_a263267_R1_H1.card_divisors_le_two_sqrt hm0
    have hs2 : r + 2 ≤ s := by omega
    nlinarith
