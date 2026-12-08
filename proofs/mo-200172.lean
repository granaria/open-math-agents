import OMAStatements.S_mo_200172
import Mathlib

/-!
# Fixed points of a 4-cycle on Elkies' S4-model of the Klein quartic (MO 200172)

Complete algebraic verification of all five clauses of `OMA.S_mo_200172.main`.
-/

namespace Mo200172

open OMA.S_mo_200172

private lemma exists_sq_eq (w : ℂ) : ∃ r : ℂ, r ^ 2 = w := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C w : Polynomial ℂ).degree ≠ 0 := by
    have hnat : (Polynomial.X ^ 2 - Polynomial.C w : Polynomial ℂ).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by
      intro h0
      rw [h0] at hnat
      simp at hnat)]
    rw [hnat]
    norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C w) hdeg
  refine ⟨r, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
  exact hr

private lemma a_ne_two {s : ℂ} (hs : s ^ 2 = -7) : a s ≠ 2 := by
  intro ha
  unfold a at ha
  have h1 : 3 * s = 7 := by linear_combination 2 * ha
  have h2 : (3 * s) ^ 2 = 7 ^ 2 := by rw [h1]
  have h3 : (9 : ℂ) * (-7) = 49 := by linear_combination h2 - 9 * hs
  norm_num at h3

private lemma disc_ne_zero {s : ℂ} (hs : s ^ 2 = -7) : (a s) ^ 2 - 4 ≠ 0 := by
  intro hΔ
  unfold a at hΔ
  have h1 : 18 * s = -70 := by
    linear_combination -4 * hΔ + 9 * hs
  have h2 : (18 * s) ^ 2 = (-70) ^ 2 := by rw [h1]
  have h3 : (324 : ℂ) * (-7) = 4900 := by linear_combination h2 - 324 * hs
  norm_num at h3

private lemma ncard_quartic_roots {s : ℂ} (hs : s ^ 2 = -7) :
    {t : ℂ | t ^ 4 + a s * t ^ 2 + 1 = 0}.ncard = 4 := by
  have hΔ : (a s) ^ 2 - 4 ≠ 0 := disc_ne_zero hs
  obtain ⟨δ, hδ⟩ := exists_sq_eq ((a s) ^ 2 - 4)
  have hδ0 : δ ≠ 0 := by
    intro h0
    rw [h0] at hδ
    exact hΔ (by linear_combination -hδ)
  let u₁ : ℂ := (-a s + δ) / 2
  let u₂ : ℂ := (-a s - δ) / 2
  have hsum : u₁ + u₂ = -a s := by dsimp only [u₁, u₂]; ring
  have hprod : u₁ * u₂ = 1 := by
    dsimp only [u₁, u₂]
    linear_combination -(1 / 4 : ℂ) * hδ
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    have : δ = 0 := by
      dsimp only [u₁, u₂] at heq
      linear_combination heq
    exact hδ0 this
  obtain ⟨r₁, hr₁⟩ := exists_sq_eq u₁
  obtain ⟨r₂, hr₂⟩ := exists_sq_eq u₂
  have hr₁_ne0 : r₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hr₁
    rw [← hr₁, zero_mul] at hprod
    norm_num at hprod
  have hr₂_ne0 : r₂ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hr₂
    rw [← hr₂, mul_zero] at hprod
    norm_num at hprod
  have h12 : r₁ ≠ -r₁ := by
    intro h
    have : (2 : ℂ) * r₁ = 0 := by linear_combination h
    have : r₁ = 0 := by
      rcases mul_eq_zero.mp this with h2 | h2
      · norm_num at h2
      · exact h2
    exact hr₁_ne0 this
  have h13 : r₁ ≠ r₂ := by
    intro h
    apply hu_ne
    rw [← hr₁, ← hr₂, h]
  have h14 : r₁ ≠ -r₂ := by
    intro h
    apply hu_ne
    rw [← hr₁, ← hr₂, h]
    ring
  have h23 : -r₁ ≠ r₂ := by
    intro h
    apply hu_ne
    rw [← hr₁, ← hr₂]
    have : r₂ ^ 2 = (-r₁) ^ 2 := by rw [h]
    linear_combination -this
  have h24 : -r₁ ≠ -r₂ := by
    intro h
    exact h13 (neg_inj.mp h)
  have h34 : r₂ ≠ -r₂ := by
    intro h
    have : (2 : ℂ) * r₂ = 0 := by linear_combination h
    have : r₂ = 0 := by
      rcases mul_eq_zero.mp this with h2 | h2
      · norm_num at h2
      · exact h2
    exact hr₂_ne0 this
  have hset : {t : ℂ | t ^ 4 + a s * t ^ 2 + 1 = 0} =
      (({r₁, -r₁, r₂, -r₂} : Finset ℂ) : Set ℂ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    have hfac : t ^ 4 + a s * t ^ 2 + 1 = (t - r₁) * (t + r₁) * (t - r₂) * (t + r₂) := by
      have ha_eq : a s = -(r₁ ^ 2 + r₂ ^ 2) := by
        rw [hr₁, hr₂]
        linear_combination -hsum
      have h1_eq : (1 : ℂ) = r₁ ^ 2 * r₂ ^ 2 := by
        rw [hr₁, hr₂, hprod]
      rw [ha_eq]
      linear_combination h1_eq
    rw [hfac]
    simp only [mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linear_combination h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
    · rintro (rfl | rfl | rfl | rfl)
      · left; left; left; rfl
      · left; left; right; ring
      · left; right; rfl
      · right; ring
  rw [hset, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

end Mo200172

theorem OMA.solution : type_of% @OMA.S_mo_200172.main := by
  intro s hs
  refine ⟨?_, ?_, ?_, ?_, Mo200172.ncard_quartic_roots hs⟩
  · intro x y z
    unfold OMA.S_mo_200172.F
    ring
  · rintro ⟨x, y, z, l, hne, hF, hy, hx, hz⟩
    by_cases hx0 : x = 0
    · have hy0 : y = 0 := by rw [hy, hx0, mul_zero]
      have hz0 : z ≠ 0 := by
        intro hz0
        exact hne (by simp [hx0, hy0, hz0])
      unfold OMA.S_mo_200172.F at hF
      rw [hx0, hy0] at hF
      have hz4 : z ^ 4 = 0 := by linear_combination hF
      exact hz0 (eq_zero_of_pow_eq_zero hz4)
    · have hl2 : l ^ 2 = -1 := by
        have h1 : (l ^ 2 + 1) * x = 0 := by linear_combination -hx - l * hy
        rcases mul_eq_zero.mp h1 with h2 | h2
        · linear_combination h2
        · exact (hx0 h2).elim
      have hl1 : l ≠ 1 := by
        intro hl1
        rw [hl1] at hl2
        norm_num at hl2
      have hz0 : z = 0 := by
        have h1 : (l - 1) * z = 0 := by linear_combination -hz
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact (hl1 (sub_eq_zero.mp h2)).elim
        · exact h2
      have hF' : (2 - OMA.S_mo_200172.a s) * x ^ 4 = 0 := by
        unfold OMA.S_mo_200172.F at hF
        rw [hy, hz0] at hF
        have h1 : (l * x) ^ 4 = (l ^ 2) ^ 2 * x ^ 4 := by ring
        have h2 : (l * x) ^ 2 = l ^ 2 * x ^ 2 := by ring
        rw [h1, h2, hl2] at hF
        linear_combination hF
      rcases mul_eq_zero.mp hF' with ha2 | hx4
      · exact Mo200172.a_ne_two hs (by linear_combination -ha2)
      · exact hx0 (eq_zero_of_pow_eq_zero hx4)
  · intro x y z l hne hF hx hy hz
    have hz0 : z = 0 := by
      by_contra hz0
      have hl1 : l = 1 := by
        have h1 : (l - 1) * z = 0 := by linear_combination -hz
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact sub_eq_zero.mp h2
        · exact (hz0 h2).elim
      have hx0 : x = 0 := by
        have : (2 : ℂ) * x = 0 := by rw [hl1] at hx; linear_combination -hx
        rcases mul_eq_zero.mp this with h2 | h2
        · norm_num at h2
        · exact h2
      have hy0 : y = 0 := by
        have : (2 : ℂ) * y = 0 := by rw [hl1] at hy; linear_combination -hy
        rcases mul_eq_zero.mp this with h2 | h2
        · norm_num at h2
        · exact h2
      unfold OMA.S_mo_200172.F at hF
      rw [hx0, hy0] at hF
      have hz4 : z ^ 4 = 0 := by linear_combination hF
      exact hz0 (eq_zero_of_pow_eq_zero hz4)
    have hx0 : x ≠ 0 := by
      intro hx0
      have hy0 : y ≠ 0 := by
        intro hy0
        exact hne (by simp [hx0, hy0, hz0])
      unfold OMA.S_mo_200172.F at hF
      rw [hx0, hz0] at hF
      have hy4 : y ^ 4 = 0 := by linear_combination hF
      exact hy0 (eq_zero_of_pow_eq_zero hy4)
    refine ⟨hz0, hx0, ?_⟩
    unfold OMA.S_mo_200172.F at hF
    rw [hz0] at hF
    field_simp [hx0]
    linear_combination hF
  · intro t ht
    unfold OMA.S_mo_200172.F
    linear_combination ht
