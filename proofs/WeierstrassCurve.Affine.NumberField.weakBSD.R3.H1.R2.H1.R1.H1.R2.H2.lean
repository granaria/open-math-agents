import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R2
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R2.H2
-- Credit: @granaria

/-
# Mellin transform and exponential series of the Hasse–Weil L-function

Proves hypothesis `H2` of `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H1.R2`:
for any elliptic curve `E` over a number field `K` and
`f(t) = ∑' n, (E.LFunction n : ℂ) * exp(-n * t)`, we establish:
1. `LocallyIntegrableOn f (Ioi 0)` (via `ContinuousOn f (Ioi 0)` and Weierstrass M-test),
2. `f =O[atTop] (fun t ↦ Real.exp (-t))`,
3. `mellin f z * (Complex.Gamma z)⁻¹ = E.LSeries z` for `3 / 2 < z.re`.

The Stepanov Hasse bound and abscissa of absolute convergence `≤ 3/2` (`TeamClaudeStepanov`,
`TeamCodexDirichlet`) are reused from `@granaria`'s merged proof
`proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H2.R1.H1.lean` (PR #224541).
-/

namespace TeamClaudeStepanov

open Polynomial Finset

open scoped Classical

section Fin1

variable {F : Type*} [Field F] [Fintype F]

lemma choose_card_mul_eq_zero (i s : ℕ) (hs0 : 0 < s) (hs : s < Fintype.card F) :
    (((Fintype.card F * i).choose s : ℕ) : F) = 0 := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have h1 : ((X + 1 : F[X]) ^ (Fintype.card F * i)) =
      expand F (Fintype.card F) ((X + 1) ^ i) := by
    rw [FiniteField.expand_card, ← pow_mul, mul_comm]
  have h2 := congrArg (fun p => coeff p s) h1
  simp only [coeff_X_add_one_pow, coeff_expand hq] at h2
  rw [h2, if_neg]
  intro hd
  exact absurd (Nat.le_of_dvd hs0 hd) (not_le.mpr hs)

lemma hasseDeriv_mul_X_pow_card (g : F[X]) (i m : ℕ) (hm : m < Fintype.card F) :
    hasseDeriv m (g * X ^ (Fintype.card F * i)) =
      hasseDeriv m g * X ^ (Fintype.card F * i) := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (m, 0)]
  · simp
  · rintro ⟨r, s⟩ hrs hne
    have hrs' : r + s = m := by simpa using hrs
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · exfalso; apply hne; subst h; simp at hrs'; simp [hrs']
      · exact h
    have hz : hasseDeriv s (X ^ (Fintype.card F * i) : F[X]) = 0 := by
      rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial,
        choose_card_mul_eq_zero i s hs0 (by omega)]
      simp
    simp [hz]
  · intro h; simp at h

end Fin1

section Poly

variable {F : Type*} [Field F]

lemma clear_mul (f p p' : F[X]) (a b : ℕ)
    (hp : ∀ m, ∃ h : F[X], h.natDegree ≤ 2 * m ∧ f ^ m * hasseDeriv m p = f ^ a * h)
    (hp' : ∀ m, ∃ h : F[X], h.natDegree ≤ 2 * m ∧ f ^ m * hasseDeriv m p' = f ^ b * h) :
    ∀ m, ∃ h : F[X], h.natDegree ≤ 2 * m ∧
      f ^ m * hasseDeriv m (p * p') = f ^ (a + b) * h := by
  choose h hd he using hp
  choose h' hd' he' using hp'
  intro m
  refine ⟨∑ rs ∈ antidiagonal m, h rs.1 * h' rs.2, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    rintro ⟨r, s⟩ hrs
    have hrs' : r + s = m := by simpa using hrs
    calc (h r * h' s).natDegree ≤ (h r).natDegree + (h' s).natDegree := natDegree_mul_le
      _ ≤ 2 * m := by have := hd r; have := hd' s; omega
  · rw [hasseDeriv_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨r, s⟩ hrs
    have hm : r + s = m := by simpa using hrs
    have e1 := he r
    have e2 := he' s
    calc f ^ m * (hasseDeriv r p * hasseDeriv s p')
        = (f ^ r * hasseDeriv r p) * (f ^ s * hasseDeriv s p') := by
          rw [← hm, pow_add]; ring
      _ = f ^ (a + b) * (h r * h' s) := by rw [e1, e2, pow_add]; ring

lemma clear_base (f : F[X]) (hf : f.natDegree = 3) :
    ∀ m, ∃ h : F[X], h.natDegree ≤ 2 * m ∧ f ^ m * hasseDeriv m f = f ^ 1 * h := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, by simp, by simp⟩
  · by_cases h3 : m ≤ 3
    · refine ⟨f ^ (m - 1) * hasseDeriv m f, ?_, ?_⟩
      · have h1 : (f ^ (m - 1)).natDegree ≤ (m - 1) * 3 := by
          have := natDegree_pow_le (p := f) (n := m - 1)
          rwa [hf] at this
        have h2 : (hasseDeriv m f).natDegree ≤ 3 - m := by
          have := natDegree_hasseDeriv_le f m
          rwa [hf] at this
        have h3 := natDegree_mul_le (p := f ^ (m - 1)) (q := hasseDeriv m f)
        omega
      · rw [← mul_assoc, ← pow_add]
        congr 2
        omega
    · refine ⟨0, by simp, ?_⟩
      rw [hasseDeriv_eq_zero_of_lt_natDegree f m (by omega)]
      simp

lemma clear_pow (f : F[X]) (hf : f.natDegree = 3) (n : ℕ) :
    ∀ m, ∃ h : F[X], h.natDegree ≤ 2 * m ∧ f ^ m * hasseDeriv m (f ^ n) = f ^ n * h := by
  induction n with
  | zero =>
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, by simp, by simp⟩
    · refine ⟨0, by simp, ?_⟩
      rw [pow_zero, hasseDeriv_eq_zero_of_lt_natDegree 1 m (by simpa using hm)]
      simp
  | succ n ih =>
    rw [pow_succ]
    exact clear_mul f (f ^ n) f n 1 ih (clear_base f hf)

lemma coeff_block_sum {K : ℕ} (q : ℕ) (A : Fin K → F[X])
    (hA : ∀ i, (A i).natDegree < q) (i : Fin K) (j : ℕ) (hj : j < q) :
    (∑ i : Fin K, A i * X ^ (q * (i : ℕ))).coeff (q * (i : ℕ) + j) = (A i).coeff j := by
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow', if_pos (by omega)]
    congr 1
    omega
  · intro i' _ hne
    rw [coeff_mul_X_pow']
    split_ifs with hle
    · apply coeff_eq_zero_of_natDegree_lt
      have hlt : (i' : ℕ) < i := by
        rcases lt_or_ge (i' : ℕ) (i : ℕ) with h | h
        · exact h
        · exfalso
          have hne' : (i : ℕ) ≠ i' := fun h' => hne (Fin.ext h'.symm)
          have h1 : q * ((i : ℕ) + 1) ≤ q * (i' : ℕ) := Nat.mul_le_mul_left q (by omega)
          rw [Nat.mul_succ] at h1
          omega
      have h1 : q * ((i' : ℕ) + 1) ≤ q * (i : ℕ) := Nat.mul_le_mul_left q hlt
      rw [Nat.mul_succ] at h1
      have := hA i'
      omega
    · rfl
  · intro h; exact absurd (Finset.mem_univ i) h

lemma block_sum_eq_zero {K : ℕ} (q : ℕ) (A : Fin K → F[X])
    (hA : ∀ i, (A i).natDegree < q)
    (h : (∑ i : Fin K, A i * X ^ (q * (i : ℕ))) = 0) : ∀ i, A i = 0 := by
  intro i
  ext j
  by_cases hj : j < q
  · rw [← coeff_block_sum q A hA i j hj, h]; simp
  · rw [coeff_zero]
    apply coeff_eq_zero_of_natDegree_lt
    have := hA i
    omega

lemma natDegree_block_sum_mod {K L : ℕ} (q : ℕ) (hLq : L ≤ q) (A : Fin K → F[X])
    (hA : ∀ i, (A i).natDegree < L)
    (h : (∑ i : Fin K, A i * X ^ (q * (i : ℕ))) ≠ 0) :
    (∑ i : Fin K, A i * X ^ (q * (i : ℕ))).natDegree % q < L := by
  set n := (∑ i : Fin K, A i * X ^ (q * (i : ℕ))).natDegree with hn
  have hc : (∑ i : Fin K, A i * X ^ (q * (i : ℕ))).coeff n ≠ 0 := by
    rw [hn, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h
  rw [finsetSum_coeff] at hc
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [coeff_mul_X_pow'] at hi
  split_ifs at hi with hle
  · have h1 := le_natDegree_of_ne_zero hi
    have h2 := hA i
    have e : n = (i : ℕ) * q + (n - q * (i : ℕ)) := by
      rw [mul_comm]; omega
    rw [e, Nat.mul_add_mod_of_lt (by omega)]
    omega
  · exact absurd rfl hi

lemma stepanov_inj {K L N q : ℕ} (hq : q = 2 * N + 1) (hL : L + 1 ≤ N)
    (f : F[X]) (hf : f.natDegree = 3) (A B : Fin K → F[X])
    (hA : ∀ i, (A i).natDegree < L) (hB : ∀ i, (B i).natDegree < L)
    (h : (∑ i : Fin K, A i * X ^ (q * (i : ℕ))) +
      f ^ N * (∑ i : Fin K, B i * X ^ (q * (i : ℕ))) = 0) :
    (∀ i, A i = 0) ∧ (∀ i, B i = 0) := by
  have hAq : ∀ i, (A i).natDegree < q := fun i => by have := hA i; omega
  have hBq : ∀ i, (B i).natDegree < q := fun i => by have := hB i; omega
  by_cases hBB : (∑ i : Fin K, B i * X ^ (q * (i : ℕ))) = 0
  · rw [hBB, mul_zero, add_zero] at h
    exact ⟨block_sum_eq_zero q A hAq h, block_sum_eq_zero q B hBq hBB⟩
  · exfalso
    have hf0 : f ≠ 0 := by
      intro h0; rw [h0] at hf; simp at hf
    have hAA : (∑ i : Fin K, A i * X ^ (q * (i : ℕ))) =
        -(f ^ N * (∑ i : Fin K, B i * X ^ (q * (i : ℕ)))) := eq_neg_of_add_eq_zero_left h
    have hne : (∑ i : Fin K, A i * X ^ (q * (i : ℕ))) ≠ 0 := by
      rw [hAA]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero N hf0) hBB)
    have hmA := natDegree_block_sum_mod q (by omega) A hA hne
    have hmB := natDegree_block_sum_mod q (by omega) B hB hBB
    rw [hAA, natDegree_neg, natDegree_mul (pow_ne_zero N hf0) hBB, natDegree_pow, hf] at hmA
    set nB := (∑ i : Fin K, B i * X ^ (q * (i : ℕ))).natDegree
    have e : N * 3 + nB = (nB / q + 1) * q + (N - 1 + nB % q) := by
      have := Nat.div_add_mod nB q
      rw [add_mul, one_mul, mul_comm (nB / q) q]
      omega
    rw [e, Nat.mul_add_mod_of_lt (by omega)] at hmA
    omega

lemma dvd_of_hasseDeriv_eval (P : F[X]) (x : F) (M : ℕ)
    (h : ∀ m < M, (hasseDeriv m P).eval x = 0) : (X - C x) ^ M ∣ P := by
  have h1 : (X : F[X]) ^ M ∣ taylor x P := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [taylor_coeff]
    exact h d hd
  obtain ⟨g, hg⟩ := h1
  have h2 : P = (taylor x P).comp (X - C x) := by
    simp [taylor_apply, comp_assoc]
  rw [h2, hg]
  simp

lemma finrank_degreeLT' (L : ℕ) : Module.finrank F (degreeLT F L) = L :=
  (degreeLTEquiv F L).finrank_eq.trans (Module.finrank_fin_fun F)

noncomputable def Tmap (K L s : ℕ) : (Fin K → degreeLT F L) →ₗ[F] F[X] :=
  ∑ i : Fin K, (LinearMap.mulRight F (X ^ (i : ℕ) : F[X])) ∘ₗ (hasseDeriv s) ∘ₗ
    (degreeLT F L).subtype ∘ₗ (LinearMap.proj i)

lemma Tmap_apply (K L s : ℕ) (A : Fin K → degreeLT F L) :
    Tmap K L s A = ∑ i : Fin K, hasseDeriv s (A i : F[X]) * X ^ (i : ℕ) := by
  simp [Tmap, LinearMap.sum_apply]

noncomputable def Qmap (K L : ℕ) (f : F[X]) (σ : F) (h : ℕ → F[X]) (m : ℕ) :
    (Fin K → degreeLT F L) × (Fin K → degreeLT F L) →ₗ[F] F[X] :=
  (LinearMap.mulLeft F (f ^ m)) ∘ₗ Tmap K L m ∘ₗ LinearMap.fst F _ _ +
    ∑ rs ∈ antidiagonal m, (LinearMap.mulLeft F (C σ * f ^ rs.2 * h rs.1)) ∘ₗ
      Tmap K L rs.2 ∘ₗ LinearMap.snd F _ _

lemma Qmap_apply (K L : ℕ) (f : F[X]) (σ : F) (h : ℕ → F[X]) (m : ℕ)
    (A B : Fin K → degreeLT F L) :
    Qmap K L f σ h m (A, B) = f ^ m * Tmap K L m A +
      ∑ rs ∈ antidiagonal m, C σ * f ^ rs.2 * h rs.1 * Tmap K L rs.2 B := by
  simp [Qmap, LinearMap.sum_apply, mul_assoc]

lemma natDegree_of_mem_degreeLT {L : ℕ} (hL : 0 < L) (p : degreeLT F L) :
    (p : F[X]).natDegree < L := by
  by_cases hp : (p : F[X]) = 0
  · rw [hp]; simpa using hL
  · exact (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.2)

lemma natDegree_Tmap_le (K L s : ℕ) (hL : 0 < L) (A : Fin K → degreeLT F L) :
    (Tmap K L s A).natDegree ≤ (L - 1 - s) + (K - 1) := by
  rw [Tmap_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  have h1 := natDegree_mul_le (p := hasseDeriv s (A i : F[X])) (q := X ^ (i : ℕ))
  have h2 := natDegree_hasseDeriv_le (A i : F[X]) s
  have h3 := natDegree_of_mem_degreeLT hL (A i)
  have h4 : (X ^ (i : ℕ) : F[X]).natDegree ≤ i := natDegree_X_pow_le _
  have := i.2
  omega

lemma natDegree_Qmap_lt (K L : ℕ) (f : F[X]) (hf : f.natDegree = 3) (σ : F) (h : ℕ → F[X])
    (hd : ∀ r, (h r).natDegree ≤ 2 * r) (m : ℕ) (hm : m < L) (hK : 0 < K)
    (A B : Fin K → degreeLT F L) :
    (Qmap K L f σ h m (A, B)).natDegree < K + L + 2 * m := by
  rw [Qmap_apply]
  have hfp : ∀ n, (f ^ n).natDegree ≤ n * 3 := fun n => by
    have := natDegree_pow_le (p := f) (n := n)
    rwa [hf] at this
  refine lt_of_le_of_lt (natDegree_add_le_of_degree_le (n := 2 * m + L + K - 2) ?_ ?_)
    (by omega)
  · have h1 := natDegree_mul_le (p := f ^ m) (q := Tmap K L m A)
    have h2 := natDegree_Tmap_le K L m (by omega) A
    have := hfp m
    omega
  · apply natDegree_sum_le_of_forall_le
    rintro ⟨r, s⟩ hrs
    have hrs' : r + s = m := by simpa using hrs
    have h1 := natDegree_mul_le (p := C σ * f ^ s * h r) (q := Tmap K L s B)
    have h2 := natDegree_mul_le (p := C σ * f ^ s) (q := h r)
    have h3 := natDegree_mul_le (p := C σ) (q := f ^ s)
    have h4 : (C σ).natDegree = 0 := natDegree_C σ
    have h5 := natDegree_Tmap_le K L s (by omega) B
    have h6 := hfp s
    have h7 := hd r
    simp only at h1 h2 h3 ⊢
    omega

end Poly

section Fin2

variable {F : Type*} [Field F] [Fintype F]

theorem stepanov_core {q N K L M : ℕ} (hcard : Fintype.card F = q) (hq : q = 2 * N + 1)
    (f : F[X]) (hf : f.natDegree = 3) (σ : F)
    (hK : 0 < K) (hL : L + 1 ≤ N) (hML : M ≤ L) (hM : 0 < M)
    (hcount : M * (K + L) + M * (M - 1) < 2 * K * L) :
    M * (Finset.univ.filter (fun x : F => f.eval x ≠ 0 ∧ f.eval x ^ N = σ)).card ≤
      q * (K + 1) := by
  subst hcard
  choose h hd he using clear_pow f hf N
  let Φ : (Fin K → degreeLT F L) × (Fin K → degreeLT F L) →ₗ[F]
      ((Σ m : Fin M, Fin (K + L + 2 * (m : ℕ))) → F) :=
    LinearMap.pi (fun md => (lcoeff F (md.2 : ℕ)) ∘ₗ Qmap K L f σ h (md.1 : ℕ))
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    have hsum : ∑ m ∈ range M, (K + L + 2 * m) = M * (K + L) + M * (M - 1) := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, mul_comm 2,
        sum_range_id_mul_two]
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_prod, Module.finrank_pi_fintype,
      Fintype.card_sigma]
    simp only [finrank_degreeLT', Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun m => K + L + 2 * m) M, hsum]
    linarith
  obtain ⟨⟨A, B⟩, hmem, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hLpos : 0 < L := by omega
  have hQ : ∀ m < M, Qmap K L f σ h m (A, B) = 0 := by
    intro m hm
    ext d
    rw [coeff_zero]
    by_cases hdlt : d < K + L + 2 * m
    · have := congrFun (LinearMap.mem_ker.mp hmem) ⟨⟨m, hm⟩, ⟨d, hdlt⟩⟩
      simpa [Φ] using this
    · apply coeff_eq_zero_of_natDegree_lt
      have := natDegree_Qmap_lt K L f hf σ h hd m (by omega) hK A B
      omega
  set P : F[X] := (∑ i : Fin K, (A i : F[X]) * X ^ (Fintype.card F * (i : ℕ))) +
      f ^ N * (∑ i : Fin K, (B i : F[X]) * X ^ (Fintype.card F * (i : ℕ))) with hP
  have hP0 : P ≠ 0 := by
    intro h0
    obtain ⟨hA0, hB0⟩ := stepanov_inj hq hL f hf (fun i => (A i : F[X]))
      (fun i => (B i : F[X])) (fun i => natDegree_of_mem_degreeLT hLpos (A i))
      (fun i => natDegree_of_mem_degreeLT hLpos (B i)) h0
    apply hne
    refine Prod.ext ?_ ?_
    · funext i; exact Subtype.ext (hA0 i)
    · funext i; exact Subtype.ext (hB0 i)
  have hderiv : ∀ m < M, hasseDeriv m P =
      (∑ i : Fin K, hasseDeriv m (A i : F[X]) * X ^ (Fintype.card F * (i : ℕ))) +
      ∑ rs ∈ antidiagonal m, hasseDeriv rs.1 (f ^ N) *
        ∑ i : Fin K, hasseDeriv rs.2 (B i : F[X]) * X ^ (Fintype.card F * (i : ℕ)) := by
    intro m hm
    rw [hP, map_add, map_sum, hasseDeriv_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      exact hasseDeriv_mul_X_pow_card _ _ _ (by omega)
    · apply Finset.sum_congr rfl
      rintro ⟨r, s⟩ hrs
      have hrs' : r + s = m := by simpa using hrs
      rw [map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact hasseDeriv_mul_X_pow_card _ _ _ (by omega)
  have hroot : ∀ x ∈ Finset.univ.filter (fun x : F => f.eval x ≠ 0 ∧ f.eval x ^ N = σ),
      (X - C x) ^ M ∣ P := by
    intro x hx
    obtain ⟨hfx, hσ⟩ := (Finset.mem_filter.mp hx).2
    apply dvd_of_hasseDeriv_eval
    intro m hm
    have hxq : ∀ i : ℕ, x ^ (Fintype.card F * i) = x ^ i := fun i => by
      rw [pow_mul, FiniteField.pow_card]
    have key : f.eval x ^ m * (hasseDeriv m P).eval x = (Qmap K L f σ h m (A, B)).eval x := by
      rw [hderiv m hm, Qmap_apply]
      simp only [Tmap_apply, eval_add, eval_mul, eval_finsetSum, eval_pow, eval_X, eval_C,
        hxq, mul_add, Finset.mul_sum (a := f.eval x ^ m)]
      congr 1
      apply Finset.sum_congr rfl
      rintro ⟨r, s⟩ hrs
      have hrs' : r + s = m := by simpa using hrs
      have hk := congrArg (eval x) (he r)
      simp only [eval_mul, eval_pow, hσ] at hk
      subst hrs'
      simp only
      rw [pow_add]
      linear_combination (f.eval x ^ s *
        ∑ i : Fin K, eval x (hasseDeriv s (B i : F[X])) * x ^ (i : ℕ)) * hk
    rw [hQ m hm, eval_zero] at key
    exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero m hfx)
  have hprod : (∏ x ∈ Finset.univ.filter (fun x : F => f.eval x ≠ 0 ∧ f.eval x ^ N = σ),
      (X - C x) ^ M) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ hroot
    intro x _ y _ hxy
    exact (pairwise_coprime_X_sub_C (K := F) (s := id) Function.injective_id hxy).pow
  have hdeg := natDegree_le_of_dvd hprod hP0
  rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow M)] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at hdeg
  have hPdeg : P.natDegree ≤ Fintype.card F * (K + 1) := by
    have hblock : ∀ D : Fin K → degreeLT F L,
        (∑ i : Fin K, (D i : F[X]) * X ^ (Fintype.card F * (i : ℕ))).natDegree ≤
          (L - 1) + Fintype.card F * (K - 1) := by
      intro D
      apply natDegree_sum_le_of_forall_le
      intro i _
      have h1 := natDegree_mul_le (p := (D i : F[X])) (q := X ^ (Fintype.card F * (i : ℕ)))
      have h2 := natDegree_of_mem_degreeLT hLpos (D i)
      have h3 : (X ^ (Fintype.card F * (i : ℕ)) : F[X]).natDegree ≤ Fintype.card F * (i : ℕ) :=
        natDegree_X_pow_le _
      have h4 : Fintype.card F * (i : ℕ) ≤ Fintype.card F * (K - 1) :=
        Nat.mul_le_mul_left _ (by have := i.2; omega)
      omega
    have e : Fintype.card F * (K + 1) = Fintype.card F * (K - 1) + 2 * Fintype.card F := by
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [e, hP]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · have := hblock A
      omega
    · have h1 := natDegree_mul_le (p := f ^ N)
        (q := ∑ i : Fin K, (B i : F[X]) * X ^ (Fintype.card F * (i : ℕ)))
      have h2 := natDegree_pow_le (p := f) (n := N)
      rw [hf] at h2
      have := hblock B
      omega
  calc M * _ = _ * M := mul_comm _ _
    _ ≤ P.natDegree := hdeg
    _ ≤ _ := hPdeg

lemma card_sq_eq (hchar : ringChar F ≠ 2) (c : F) :
    (Finset.univ.filter (fun z : F => z ^ 2 = c)).card =
      if c = 0 then 1 else if c ^ (Fintype.card F / 2) = 1 then 2 else 0 := by
  split_ifs with h0 h1
  · subst h0
    rw [Finset.card_eq_one]
    exact ⟨0, by ext z; simp⟩
  · obtain ⟨w, hw⟩ := (FiniteField.isSquare_iff hchar h0).mpr h1
    have hw0 : w ≠ 0 := by
      rintro rfl; apply h0; simpa using hw
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    have hne : w ≠ -w := by
      intro h
      have h' : 2 * w = 0 := by linear_combination h
      exact (mul_ne_zero h2 hw0) h'
    have hset : Finset.univ.filter (fun z : F => z ^ 2 = c) = {w, -w} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [hw, ← pow_two, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hne]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    exact h1 ((FiniteField.isSquare_iff hchar h0).mp ⟨z, by rw [← hz, pow_two]⟩)

def pointEquiv (W : WeierstrassCurve F) :
    W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Nonsingular p.1 p.2} where
  toFun P := match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun o := match o with
    | none => .zero
    | some p => .some p.1.1 p.1.2 p.2
  left_inv P := by cases P <;> rfl
  right_inv o := by cases o <;> rfl

noncomputable def cubic (W : WeierstrassCurve F) : F[X] :=
  C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆

omit [Fintype F] in
lemma natDegree_cubic {W : WeierstrassCurve F} (h4 : (4 : F) ≠ 0) :
    (cubic W).natDegree = 3 := by
  apply le_antisymm
  · unfold cubic
    compute_degree
  · refine le_natDegree_of_ne_zero ?_
    simp [cubic, h4]

lemma card_points (hchar : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card W.toAffine.Point = 1 +
      (Finset.univ.filter (fun x : F => (cubic W).eval x = 0)).card +
      2 * (Finset.univ.filter (fun x : F => (cubic W).eval x ≠ 0 ∧
        (cubic W).eval x ^ (Fintype.card F / 2) = 1)).card := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  rw [Nat.card_congr (pointEquiv W), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ x : F, (∑ y : F, if W.toAffine.Nonsingular x y then 1 else 0) =
      (if (cubic W).eval x = 0 then 1 else 0) +
      2 * (if (cubic W).eval x ≠ 0 ∧ (cubic W).eval x ^ (Fintype.card F / 2) = 1
        then 1 else 0) := by
    intro x
    rw [← Finset.card_filter]
    have hb : (Finset.univ.filter (fun y : F => W.toAffine.Nonsingular x y)).card =
        (Finset.univ.filter (fun z : F => z ^ 2 = (cubic W).eval x)).card := by
      apply Finset.card_bij' (fun y _ => 2 * y + W.a₁ * x + W.a₃)
        (fun z _ => (z - W.a₁ * x - W.a₃) / 2)
      · intro y hy
        have hy' := (Finset.mem_filter.mp hy).2
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
          WeierstrassCurve.Affine.equation_iff] at hy'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cubic, eval_add, eval_mul,
          eval_C, eval_pow, eval_X, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆]
        simp only [WeierstrassCurve.toAffine] at hy'
        linear_combination 4 * hy'
      · intro z hz
        have hz' := (Finset.mem_filter.mp hz).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
          WeierstrassCurve.Affine.equation_iff]
        simp only [cubic, eval_add, eval_mul,
          eval_C, eval_pow, eval_X, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆] at hz'
        simp only [WeierstrassCurve.toAffine]
        field_simp
        linear_combination hz'
      · intro y _
        field_simp
        ring
      · intro z _
        field_simp
        ring
    rw [hb, card_sq_eq hchar]
    split_ifs <;> simp_all
  simp only [hinner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter]
  ring

lemma params_arith (q N M : ℕ) (hq : q = 2 * N + 1) (hM1 : M * M ≤ q) (hM5 : 5 ≤ M) :
    M ≤ N - 1 ∧ M * (M / 2 + 3 + (N - 1)) + M * (M - 1) < 2 * (M / 2 + 3) * (N - 1) := by
  have h5 : 5 * M ≤ M * M := Nat.mul_le_mul_right M hM5
  refine ⟨by omega, ?_⟩
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hMM : M * (M - 1) + M = M * M := by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  suffices hs : M * (M / 2 + 3 + L) + M * M < 2 * (M / 2 + 3) * L + M by omega
  obtain ⟨k, hk⟩ : ∃ k, M = 2 * k ∨ M = 2 * k + 1 := ⟨M / 2, by omega⟩
  rcases hk with rfl | rfl
  · have e : 2 * k / 2 = k := by omega
    rw [e]
    have hk3 : 3 ≤ k := by omega
    nlinarith [Nat.mul_le_mul_right k hk3]
  · have e : (2 * k + 1) / 2 = k := by omega
    rw [e]
    have hk2 : 2 ≤ k := by omega
    nlinarith [Nat.mul_le_mul_right k hk2]

lemma real_bound (q M K s : ℕ) (hM : 0 < M) (hlt : q < (M + 1) * (M + 1))
    (hK : 2 * K ≤ M + 6) (h : M * s ≤ q * (K + 1)) :
    (s : ℝ) ≤ (q : ℝ) / 2 + 8 * Real.sqrt (q : ℝ) := by
  have hr0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hrr : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = q := Real.mul_self_sqrt (Nat.cast_nonneg q)
  set r := Real.sqrt (q : ℝ)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlt' : (q : ℝ) < ((M : ℝ) + 1) * ((M : ℝ) + 1) := by exact_mod_cast hlt
  have hK' : 2 * (K : ℝ) ≤ (M : ℝ) + 6 := by exact_mod_cast hK
  have h' : (M : ℝ) * s ≤ q * ((K : ℝ) + 1) := by exact_mod_cast h
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hrM : r ≤ 2 * M := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have h1 : 2 * (M : ℝ) * s ≤ q * ((M : ℝ) + 8) := by nlinarith
  have h2 : 8 * (r * r) ≤ 16 * M * r := by nlinarith
  have key : 2 * (M : ℝ) * s ≤ 2 * (M : ℝ) * ((q : ℝ) / 2 + 8 * r) := by nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

end Fin2

theorem stepanov_hasse_bound {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hq : 32 ≤ Fintype.card F)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    |((Fintype.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ))| ≤
      20 * Real.sqrt (Fintype.card F : ℝ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hf : (cubic W).natDegree = 3 := natDegree_cubic h4
  have hf0 : cubic W ≠ 0 := by
    intro h0; rw [h0] at hf; simp at hf
  set q := Fintype.card F with hqdef
  set N := q / 2 with hN
  have hodd : q = 2 * N + 1 := by
    have := FiniteField.odd_card_of_char_ne_two hchar
    omega
  set M := Nat.sqrt q with hMdef
  have hM1 : M * M ≤ q := Nat.sqrt_le q
  have hM2 : q < (M + 1) * (M + 1) := Nat.lt_succ_sqrt q
  have hM5 : 5 ≤ M := Nat.le_sqrt.mpr (by omega)
  obtain ⟨hML, hcount⟩ := params_arith q N M hodd hM1 hM5
  have hbound : ∀ σ : F, ((Finset.univ.filter
      (fun x : F => (cubic W).eval x ≠ 0 ∧ (cubic W).eval x ^ N = σ)).card : ℝ) ≤
      (q : ℝ) / 2 + 8 * Real.sqrt (q : ℝ) := by
    intro σ
    have hcore := stepanov_core (K := M / 2 + 3) (L := N - 1) (M := M) hqdef.symm hodd
      (cubic W) hf σ (by omega) (by omega) hML (by omega) hcount
    exact real_bound q M (M / 2 + 3) _ (by omega) hM2 (by omega) hcore
  have hpts := card_points hchar W
  rw [← hqdef, ← hN] at hpts
  set S0 := (Finset.univ.filter (fun x : F => (cubic W).eval x = 0)).card with hS0
  set Spos := (Finset.univ.filter
    (fun x : F => (cubic W).eval x ≠ 0 ∧ (cubic W).eval x ^ N = 1)).card with hSpos
  set Sneg := (Finset.univ.filter
    (fun x : F => (cubic W).eval x ≠ 0 ∧ (cubic W).eval x ^ N = -1)).card with hSneg
  have hpos := hbound 1
  have hneg := hbound (-1)
  rw [← hSpos] at hpos
  rw [← hSneg] at hneg
  have hS0le : S0 ≤ 3 := by
    have hsub : Finset.univ.filter (fun x : F => (cubic W).eval x = 0) ⊆
        (cubic W).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hf0]
      exact (Finset.mem_filter.mp hx).2
    calc S0 ≤ (cubic W).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card (cubic W).roots := Multiset.toFinset_card_le _
      _ ≤ (cubic W).natDegree := card_roots' _
      _ = 3 := hf
  have hpart : S0 + Spos + Sneg = q := by
    rw [hS0, hSpos, hSneg, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hqdef, ← Finset.card_univ,
      Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro x _
    have hne1 : (1 : F) ≠ -1 := by
      intro h
      apply h2
      linear_combination h
    by_cases hx : (cubic W).eval x = 0
    · simp [hx]
    · rcases FiniteField.pow_dichotomy hchar hx with h | h
      · rw [← hqdef, ← hN] at h
        simp [hx, h, hne1]
      · rw [← hqdef, ← hN] at h
        simp [hx, h, hne1.symm]
  have hr5 : (5 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (25 : ℝ) ≤ q := by exact_mod_cast (by omega : 25 ≤ q)
    linarith
  have hpartR : (S0 : ℝ) + Spos + Sneg = q := by exact_mod_cast hpart
  have hptsR : (Nat.card W.toAffine.Point : ℝ) = 1 + S0 + 2 * Spos := by exact_mod_cast hpts
  have hS0R : (S0 : ℝ) ≤ 3 := by exact_mod_cast hS0le
  have hS0nn : (0 : ℝ) ≤ S0 := Nat.cast_nonneg _
  rw [hptsR, abs_le]
  constructor <;> linarith

end TeamClaudeStepanov

namespace TeamCodexDirichlet

open Polynomial WeierstrassCurve Finset

/- ### Part A: Elementary 2-root point bound for any Weierstrass curve over a finite field -/

lemma point_card_le_two_mul_add_one {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) :
    Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let Q (x : F) : F[X] :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hQ_deg : ∀ x : F, (Q x).natDegree = 2 := by
    intro x
    have hmon : (Q x).Monic := by
      unfold Q
      have h1 : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : F[X]).Monic := by
        refine (monic_X_pow 2).add_of_left ?_
        calc (C (W.a₁ * x + W.a₃) * X).degree ≤ (C (W.a₁ * x + W.a₃)).degree + X.degree :=
              degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
          _ < (X ^ 2 : F[X]).degree := by simp
      have h2 : (C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) : F[X]).degree <
          (X ^ 2 + C (W.a₁ * x + W.a₃) * X : F[X]).degree := by
        have hd : (X ^ 2 + C (W.a₁ * x + W.a₃) * X : F[X]).degree = 2 := by
          rw [degree_add_eq_left_of_degree_lt]
          · simp
          · calc (C (W.a₁ * x + W.a₃) * X).degree ≤ (C (W.a₁ * x + W.a₃)).degree + X.degree :=
                  degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
              _ < (X ^ 2 : F[X]).degree := by simp
        rw [hd]
        exact degree_C_le.trans_lt (by decide)
      exact h1.sub_of_left h2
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
    · cases h
      rfl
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

lemma one_le_point_card {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve.Affine F) : 1 ≤ Nat.card W.Point := by
  have hle := point_card_le_two_mul_add_one W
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

/- ### Part B: Quadratic recurrence root bound for |a| ≤ q (gives r < q, works in ALL char!) -/

lemma inv_quadratic_coeff_bound_trivial {a q : ℤ} {g : PowerSeries ℤ}
    (hq : 2 ≤ q) (ha : |a| ≤ q)
    (hmul : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < (q : ℝ) ∧ ∀ k : ℕ, (|g.coeff k| : ℝ) ≤ (k + 1 : ℝ) * r ^ k := by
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
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have haR : |(a : ℝ)| ≤ (q : ℝ) := by exact_mod_cast ha
  have hroots : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (q : ℂ) ∧ ‖α‖ < (q : ℝ) ∧ ‖β‖ < (q : ℝ) := by
    by_cases hdisc : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ)
    · let s : ℝ := Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2)
      let α : ℂ := ((a : ℝ) / 2 : ℝ) + ((s / 2 : ℝ) : ℂ) * Complex.I
      let β : ℂ := ((a : ℝ) / 2 : ℝ) - ((s / 2 : ℝ) : ℂ) * Complex.I
      have hs2 : s ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
      refine ⟨α, β, ?_, ?_, ?_, ?_⟩
      · simp only [α, β]; push_cast; ring
      · simp only [α, β]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        have hcalc : ((((a : ℝ) / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I) *
            ((((a : ℝ) / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * Complex.I) =
            ((((a : ℝ) ^ 2 + s ^ 2) / 4 : ℝ) : ℂ) := by
          push_cast; linear_combination -(((s : ℂ) / 2) ^ 2) * hI
        rw [hcalc, hs2]
        push_cast; ring
      · have hnsq : ‖α‖ ^ 2 = (q : ℝ) := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [α, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
            Complex.add_im, Complex.mul_im, mul_one, zero_add]
          nlinarith
        have hlt : ‖α‖ ^ 2 < (q : ℝ) ^ 2 := by nlinarith
        nlinarith [norm_nonneg α]
      · have hnsq : ‖β‖ ^ 2 = (q : ℝ) := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [β, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
            Complex.sub_im, Complex.mul_im, mul_one, zero_sub]
          nlinarith
        have hlt : ‖β‖ ^ 2 < (q : ℝ) ^ 2 := by nlinarith
        nlinarith [norm_nonneg β]
    · push Not at hdisc
      let s : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * (q : ℝ))
      have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s ^ 2 = (a : ℝ) ^ 2 - 4 * (q : ℝ) := Real.sq_sqrt (by linarith)
      have hs_lt : s < (q : ℝ) := by
        have h1 : (a : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith [abs_le.mp haR]
        have h2 : s ^ 2 < (q : ℝ) ^ 2 := by linarith
        nlinarith
      let αR : ℝ := ((a : ℝ) + s) / 2
      let βR : ℝ := ((a : ℝ) - s) / 2
      refine ⟨(αR : ℂ), (βR : ℂ), ?_, ?_, ?_, ?_⟩
      · push_cast [αR, βR]; ring
      · have hmulR : αR * βR = (q : ℝ) := by
          dsimp only [αR, βR]; nlinarith
        exact_mod_cast hmulR
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        have := abs_le.mp haR
        constructor <;> dsimp only [αR] <;> linarith
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        have := abs_le.mp haR
        constructor <;> dsimp only [βR] <;> linarith
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := hroots
  have hformula : ∀ k : ℕ, (g.coeff k : ℂ) = ∑ j ∈ range (k + 1), α ^ j * β ^ (k - j) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [hg0]
    | one =>
      simp only [hg1, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
        mul_one, Nat.sub_zero, Nat.sub_self]
      rw [add_comm, hsum]
    | more m hm0 hm1 =>
      have hstepC : (g.coeff (m + 2) : ℂ) = (a : ℂ) * (g.coeff (m + 1) : ℂ) - (q : ℂ) * (g.coeff m : ℂ) := by
        exact_mod_cast hgstep m
      rw [hstepC, hm1, hm0, ← hsum, ← hprod]
      rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ j ∈ range (m + 2), α * (α ^ j * β ^ (m + 1 - j)) =
          α ^ (m + 2) + ∑ j ∈ range (m + 1), α * β * (α ^ j * β ^ (m - j)) := by
        rw [Finset.sum_range_succ, add_comm]
        congr 1
        · simp [pow_succ']
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : m + 1 - j = (m - j) + 1 := by omega
          rw [hsub, pow_succ']
          ring
      have h2 : ∑ j ∈ range (m + 2), β * (α ^ j * β ^ (m + 1 - j)) =
          ∑ j ∈ range (m + 2), α ^ j * β ^ (m + 2 - j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 2 - j = (m + 1 - j) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      rw [h1, h2]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one]
      ring
  refine ⟨max ‖α‖ ‖β‖, le_trans (norm_nonneg α) (le_max_left _ _), max_lt hα hβ, fun k ↦ ?_⟩
  have hnorm : (|g.coeff k| : ℝ) = ‖(g.coeff k : ℂ)‖ := by simp
  rw [hnorm, hformula k]
  calc ‖∑ j ∈ range (k + 1), α ^ j * β ^ (k - j)‖
      ≤ ∑ j ∈ range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (k + 1), (max ‖α‖ ‖β‖) ^ k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖α‖ ^ j * ‖β‖ ^ (k - j)
            ≤ (max ‖α‖ ‖β‖) ^ j * (max ‖α‖ ‖β‖) ^ (k - j) := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = (max ‖α‖ ‖β‖) ^ (j + (k - j)) := (pow_add _ _ _).symm
          _ = (max ‖α‖ ‖β‖) ^ k := by rw [Nat.add_sub_of_le hjk]
    _ = (k + 1 : ℝ) * (max ‖α‖ ‖β‖) ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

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
      ext x
      simp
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

private lemma inv_quadratic_coeff_bound_sqrt {a q : ℤ} {g : PowerSeries ℤ}
    (hq : 2 ≤ q) (ha : |(a : ℝ)| ≤ 20 * Real.sqrt q)
    (hmul : (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) * g = 1) :
    ∀ k : ℕ, (|g.coeff k| : ℝ) ≤ (21 * Real.sqrt q) ^ k := by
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
  have hs := Real.sq_sqrt hq0
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [hg0]
  | one => simp only [hg1, pow_one]; linarith [Real.sqrt_nonneg (q : ℝ)]
  | more m hm0 hm1 =>
    rw [hgstep, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    calc
      _ ≤ |(a : ℝ) * (g.coeff (m + 1) : ℝ)| + |(q : ℝ) * (g.coeff m : ℝ)| := abs_sub _ _
      _ ≤ (20 * Real.sqrt q) * (21 * Real.sqrt q) ^ (m + 1) +
          (q : ℝ) * (21 * Real.sqrt q) ^ m := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0]
        gcongr
      _ = (420 * (Real.sqrt q) ^ 2 + q) * (21 * Real.sqrt q) ^ m := by ring
      _ ≤ (21 * Real.sqrt q) ^ 2 * (21 * Real.sqrt q) ^ m := by
        gcongr
        nlinarith
      _ = _ := by ring

private lemma local_cases {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) :
    let V := (W.minimal R).reduction R
    let q := Nat.card (IsLocalRing.ResidueField R)
    let a : ℤ := q + 1 - (Nat.card V.toAffine.Point : ℤ)
    (V.IsElliptic ∧ (1 - PowerSeries.C a * PowerSeries.X +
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
    refine ⟨(WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp h1, ?_⟩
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
    split_ifs with hk
    · subst hk; simp
    · simp

private lemma char_ne_two_of_norm {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (hp : 2 ^ Module.finrank ℚ K < absNorm p.asIdeal) :
    ringChar (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) ≠ 2 := by
  intro hc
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
  have hz := (ringChar.spec (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) 2).mpr (hc ▸ dvd_rfl)
  have hm : (2 : 𝓞 K) ∈ p.asIdeal := by
    rw [← hker, RingHom.mem_ker, map_ofNat]
    exact hz
  have hd : p.asIdeal ∣ Ideal.span {(2 : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr (p.asIdeal.span_singleton_le_iff_mem.mpr hm)
  have hn := map_dvd Ideal.absNorm hd
  have hv := Ideal.absNorm_span_natCast (S := 𝓞 K) 2
  rw [RingOfIntegers.rank] at hv
  change (Ideal.span {(2 : 𝓞 K)}).absNorm = _ at hv
  rw [hv] at hn
  exact hp.not_ge (Nat.le_of_dvd (by positivity) hn)

private lemma local_trivial {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (W : WeierstrassCurve F) (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < (Nat.card (IsLocalRing.ResidueField R) : ℝ) ∧
      ∀ k : ℕ, (|(W.localPowerSeries R).coeff k| : ℝ) ≤ (k + 1 : ℝ) * r ^ k := by
  let V := (W.minimal R).reduction R
  let q := Nat.card (IsLocalRing.ResidueField R)
  have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  rcases local_cases (R := R) W with ⟨_, hm⟩ | hb
  · have h1 := one_le_point_card V.toAffine
    have h2 := point_card_le_two_mul_add_one V.toAffine
    change Nat.card V.toAffine.Point ≤ 2 * q + 1 at h2
    have ha : |(q : ℤ) + 1 - (Nat.card V.toAffine.Point : ℤ)| ≤ q := abs_le.mpr (by omega)
    exact inv_quadratic_coeff_bound_trivial (by exact_mod_cast hq) ha hm
  · refine ⟨1, zero_le_one, by exact_mod_cast hq, fun k ↦ ?_⟩
    have hk : (|(W.localPowerSeries R).coeff k| : ℝ) ≤ 1 := by exact_mod_cast hb k
    simp only [one_pow, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma sparse_summable {q : ℕ} (hq : 1 < q) (g : PowerSeries ℤ)
    {r σ : ℝ} (hr : 0 ≤ r) (hrq : r < q) (hσ : 1 < σ)
    (hb : ∀ k : ℕ, (|g.coeff k| : ℝ) ≤ (k + 1 : ℝ) * r ^ k) :
    LSeriesSummable (fun n ↦ ((|(ofPowerSeries q g n : ℤ)| : ℝ) : ℂ)) σ := by
  let f := fun n ↦ ((|(ofPowerSeries q g n : ℤ)| : ℝ) : ℂ)
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q := by linarith
  let t := r / (q : ℝ) ^ σ
  have ht0 : 0 ≤ t := div_nonneg hr (by positivity)
  have ht : t < 1 := by
    apply (div_lt_one (by positivity : 0 < (q : ℝ) ^ σ)).mpr
    exact hrq.trans_le (by simpa using Real.rpow_le_rpow_of_exponent_le hqR.le hσ.le)
  have hg : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * t ^ k) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using ht : ‖t‖ < 1)
    simpa [add_mul] using h.add (summable_geometric_of_lt_one ht0 ht)
  change Summable (LSeries.term f σ)
  refine ((pow_right_strictMono₀ hq).injective.summable_iff ?_).mp ?_
  · intro n hn
    have hf : ofPowerSeries q g n = 0 := by
      rw [ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn, Pi.zero_apply]
    simp [LSeries.term, f, hf]
  · apply hg.of_norm_bounded
    intro k
    change ‖LSeries.term f σ (q ^ k)‖ ≤ _
    rw [LSeries.norm_term_eq, if_neg (pow_ne_zero _ (by omega : q ≠ 0)), Complex.ofReal_re]
    simp only [f, ofPowerSeries_apply_pow hq, Complex.norm_real, Real.norm_eq_abs, abs_abs,
      Nat.cast_pow]
    rw [← Real.rpow_natCast_mul (le_of_lt hpos), mul_comm (k : ℝ) σ,
      Real.rpow_mul hpos.le, Real.rpow_natCast]
    calc
      _ ≤ ((k : ℝ) + 1) * r ^ k / ((q : ℝ) ^ σ) ^ k := by gcongr; exact hb k
      _ = _ := by rw [show t = _ from rfl, div_pow]; ring

private noncomputable def idealCount (K : Type) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

private lemma ideal_norm_summable (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n ↦ ((idealCount K n : ℝ) : ℂ)) s := by
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) _ (fun n ↦ Nat.cast_nonneg _)
    zero_le_one (by simpa using hs)
  apply Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := dedekindZeta_residue K)
  simp only [Real.rpow_one, idealCount]
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private lemma weighted_ideal_summable (K : Type) [Field K] [NumberField K]
    (d σ : ℝ) (hs : 1 < σ - d) :
    LSeriesSummable (fun n : ℕ ↦ (((n : ℝ) ^ d * idealCount K n : ℝ) : ℂ)) σ := by
  have h := (ideal_norm_summable K hs).norm
  refine h.of_norm_bounded fun n ↦ ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ (n : ℝ) ^ d * idealCount K n by positivity), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (idealCount K n))]
    rw [Real.rpow_sub hn']
    exact le_of_eq (by field_simp)

private lemma convolution_majorant {a b : ArithmeticFunction ℤ} {u v : ℕ → ℝ}
    (ha : ∀ n, |(a n : ℝ)| ≤ u n) (hb : ∀ n, |(b n : ℝ)| ≤ v n) (n : ℕ) :
    |((a * b) n : ℝ)| ≤ LSeries.convolution u v n := by
  rw [ArithmeticFunction.mul_apply, Int.cast_sum, LSeries.convolution_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))

private lemma summable_real_conv {u v : ℕ → ℝ} {σ : ℝ}
    (hu : LSeriesSummable (fun n ↦ (u n : ℂ)) σ)
    (hv : LSeriesSummable (fun n ↦ (v n : ℂ)) σ) :
    LSeriesSummable (fun n ↦ ((LSeries.convolution (R := ℝ) u v n : ℝ) : ℂ)) σ := by
  simpa only [LSeries.convolution_def, Complex.ofReal_sum, Complex.ofReal_mul] using hu.convolution hv

private lemma small_product {ι : Type*} (f : ι → ArithmeticFunction ℤ) (s : Finset ι)
    {σ : ℝ} (hσ : 1 < σ)
    (hl : ∀ p ∈ s, LSeriesSummable (fun n ↦ ((|(f p n : ℝ)| : ℝ) : ℂ)) σ) :
    ∃ H : ℕ → ℝ, (∀ n, |((∏ p ∈ s, f p) n : ℝ)| ≤ H n) ∧
      LSeriesSummable (fun n ↦ (H n : ℂ)) σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun n ↦ ((1 : ArithmeticFunction ℝ) n), fun n ↦ ?_, ?_⟩
    · simp [ArithmeticFunction.one_apply]; split <;> norm_num
    · apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ (by simpa using hσ)
      intro n _
      simp [ArithmeticFunction.one_apply]
      split <;> norm_num
  | @insert p s hp ih =>
    obtain ⟨H, hH, hsum⟩ := ih (fun i hi ↦ hl i (Finset.mem_insert_of_mem hi))
    refine ⟨LSeries.convolution (fun n ↦ |(f p n : ℝ)|) H, ?_, summable_real_conv (hl p (by simp)) hsum⟩
    intro n
    rw [Finset.prod_insert hp]
    exact convolution_majorant (fun _ ↦ le_rfl) hH n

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
    refine (convolution_majorant (hp p (by simp)) (ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))) n).trans ?_
    rw [LSeries.convolution_def, ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.mul_sum]
    apply le_of_eq
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have he := (Nat.mem_divisorsAntidiagonal.mp hij).1
    rw [Nat.cast_mul, mul_mul_mul_comm, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ← Nat.cast_mul, he]

theorem abscissa_le_three_halves_of_hasse
    (hHasse : ∀ (F : Type) [Field F] [Fintype F],
      ringChar F ≠ 2 → 32 ≤ Fintype.card F →
      ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      |((Fintype.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ))| ≤
        20 * Real.sqrt (Fintype.card F : ℝ))
    {K : Type} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    LSeries.abscissaOfAbsConv (fun n => (E.LFunction n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) := by
  classical
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro σ hσ
  let ε := (σ - 3 / 2) / 2
  let d := 1 / 2 + ε
  have he : 0 < ε := by dsimp [ε]; linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hσd : 1 < σ - d := by dsimp [d, ε]; linarith
  have hσ1 : 1 < σ := by linarith
  let P := HeightOneSpectrum (𝓞 K)
  let q (p : P) := Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers K))
  let g (p : P) := (E.baseChange (p.adicCompletion K)).localPowerSeries (p.adicCompletionIntegers K)
  let f (p : P) := ArithmeticFunction.ofPowerSeries (q p) (g p)
  let z (p : P) := ArithmeticFunction.ofPowerSeries (absNorm p.asIdeal) (PowerSeries.mk fun _ ↦ (1 : ℕ))
  have hq : ∀ p : P, q p = absNorm p.asIdeal := residueField_card_eq_absNorm
  have hq1 (p : P) : 1 < q p := (hq p) ▸ NumberField.HeightOneSpectrum.one_lt_absNorm p
  let : Northcott q := (funext hq) ▸ northcott_absNorm_heightOneSpectrum
  have hcut : ∀ᶠ n : ℕ in atTop, (21 : ℝ) ≤ (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 21
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hcut.and ((eventually_ge_atTop 32).and
    (eventually_gt_atTop (2 ^ Module.finrank ℚ K))))
  have hfin : {p : P | q p < B}.Finite :=
    (Northcott.finite_le (h := q) B).subset fun p (hp : q p < B) ↦ (show q p ≤ B from hp.le)
  let S₀ := hfin.toFinset
  have hS (p : P) : p ∈ S₀ ↔ q p < B := hfin.mem_toFinset
  have hlarge (p : P) (hp : p ∉ S₀) (k : ℕ) :
      |((g p).coeff k : ℝ)| ≤ ((q p : ℝ) ^ d) ^ k := by
    obtain ⟨h21, h32, hram⟩ := hB (q p) (le_of_not_gt (fun h ↦ hp ((hS p).mpr h)))
    let R := p.adicCompletionIntegers K
    let W := E.baseChange (p.adicCompletion K)
    let V := (W.minimal R).reduction R
    have hqpos : (0 : ℝ) < q p := by exact_mod_cast (show 0 < q p by have := hq1 p; omega)
    rcases local_cases (R := R) W with ⟨hV, hm⟩ | hb
    · let : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (show q p ≠ 0 by omega)
      let _ := Fintype.ofFinite (IsLocalRing.ResidueField R)
      let : V.IsElliptic := hV
      have hcard : Fintype.card (IsLocalRing.ResidueField R) = q p :=
        Nat.card_eq_fintype_card.symm
      have hc := char_ne_two_of_norm p ((hq p) ▸ hram)
      have ha := hHasse (IsLocalRing.ResidueField R) hc (hcard ▸ h32) V
      rw [hcard] at ha
      have ha' : |(((q p : ℤ) + 1 - (Nat.card V.toAffine.Point : ℤ) : ℤ) : ℝ)| ≤
          20 * Real.sqrt (q p : ℝ) := by push_cast; exact ha
      have hl := inv_quadratic_coeff_bound_sqrt (by exact_mod_cast hq1 p) ha' hm k
      rw [Int.cast_natCast] at hl
      refine hl.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [show d = 1 / 2 + ε from rfl, Real.rpow_add hqpos, ← Real.sqrt_eq_rpow, mul_comm]
      gcongr
    · have h1 : (1 : ℝ) ≤ (q p : ℝ) := by exact_mod_cast (hq1 p).le
      exact (show |((g p).coeff k : ℝ)| ≤ 1 by exact_mod_cast hb k).trans
        (one_le_pow₀ (Real.one_le_rpow h1 hd))
  have hpoint (p : P) (hp : p ∉ S₀) (n : ℕ) :
      |(f p n : ℝ)| ≤ (n : ℝ) ^ d * z p n := by
    by_cases hn : ∃ k : ℕ, q p ^ k = n
    · obtain ⟨k, rfl⟩ := hn
      change |(ofPowerSeries (q p) (g p) (q p ^ k) : ℝ)| ≤
        ((q p ^ k : ℕ) : ℝ) ^ d * (ofPowerSeries (absNorm p.asIdeal) _ (q p ^ k) : ℕ)
      rw [← hq p, ofPowerSeries_apply_pow (hq1 p), ofPowerSeries_apply_pow (hq1 p),
        PowerSeries.coeff_mk, Nat.cast_one, mul_one, Nat.cast_pow,
        ← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm (k : ℝ) d,
        Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      exact hlarge p hp k
    · have hf : f p n = 0 := by
        change ofPowerSeries (q p) (g p) n = 0
        rw [ofPowerSeries_apply (hq1 p), Function.extend_apply' _ _ _ hn, Pi.zero_apply]
      rw [hf, Int.cast_zero, abs_zero]
      positivity
  obtain ⟨H, hH, hHsum⟩ := small_product f S₀ hσ1 (by
    intro p _
    obtain ⟨r, hr, hrq, hb⟩ := local_trivial (E.baseChange (p.adicCompletion K)) (hq1 p)
    exact sparse_summable (hq1 p) (g p) hr hrq hσ1 hb)
  let T (n : ℕ) := (n : ℝ) ^ d * idealCount K n
  have hsum := summable_real_conv hHsum (weighted_ideal_summable K d σ hσd)
  apply hsum.norm.of_norm_bounded
  intro n
  apply LSeries.norm_term_le
  have hev := tendsTo_eulerProduct_ofPowerSeries q g (fun p ↦ localPowerSeries_constantCoeff _) n
  obtain ⟨S, hsub, hval⟩ := ((eventually_ge_atTop S₀).and hev).exists
  change (∏ p ∈ S, f p) n = E.LFunction n at hval
  have hT (m : ℕ) : |((∏ p ∈ S \ S₀, f p) m : ℝ)| ≤ T m := by
    by_cases hm : m = 0
    · subst m
      simp only [ArithmeticFunction.map_zero, Int.cast_zero, abs_zero]
      unfold T
      positivity
    have hb := large_product f z (S \ S₀) d (fun p hp ↦ hpoint p (Finset.mem_sdiff.mp hp).2) m
    have hc := card_smooth_ideals_le (S \ S₀) m hm
    have hcount : (∏ p ∈ S \ S₀, z p) m ≤ idealCount K m :=
      hc.trans (Set.ncard_le_ncard (fun _ h ↦ h.1) (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) m))
    exact hb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (by positivity))
  rw [← hval, ← Finset.prod_sdiff hsub, mul_comm]
  have hb := convolution_majorant hH hT n
  rw [Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact hb.trans (le_abs_self _)

end TeamCodexDirichlet

namespace MellinLSeriesBridge

open Filter Set MeasureTheory Asymptotics Complex
open scoped Topology

private lemma summable_sq_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * δ)) := by
  have hgeom : Summable (fun n : ℕ ↦ (4 / δ) ^ 2 * (Real.exp (-(δ / 2))) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left ((4 / δ) ^ 2)
  refine hgeom.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
  have hy_nonneg : 0 ≤ (n : ℝ) * (δ / 4) := by positivity
  have hy_le : (n : ℝ) * (δ / 4) ≤ Real.exp ((n : ℝ) * (δ / 4)) := by
    linarith [Real.add_one_le_exp ((n : ℝ) * (δ / 4))]
  have hsq : ((n : ℝ) * (δ / 4)) ^ 2 ≤ Real.exp ((n : ℝ) * (δ / 2)) := by
    calc
      ((n : ℝ) * (δ / 4)) ^ 2 ≤ (Real.exp ((n : ℝ) * (δ / 4))) ^ 2 := by
        nlinarith [Real.exp_pos ((n : ℝ) * (δ / 4))]
      _ = Real.exp ((n : ℝ) * (δ / 4) + (n : ℝ) * (δ / 4)) := by
        rw [sq, ← Real.exp_add]
      _ = Real.exp ((n : ℝ) * (δ / 2)) := by ring_nf
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(n : ℝ) * δ)).le)
    (sq_nonneg (4 / δ))
  have hlhs : (4 / δ) ^ 2 * (((n : ℝ) * (δ / 4)) ^ 2 * Real.exp (-(n : ℝ) * δ)) =
      (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * δ) := by
    field_simp
  have hrhs : (4 / δ) ^ 2 * (Real.exp ((n : ℝ) * (δ / 2)) * Real.exp (-(n : ℝ) * δ)) =
      (4 / δ) ^ 2 * (Real.exp (-(δ / 2))) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma coeff_bound_of_LSeriesSummable_two {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (h2 : LSeriesSummable a 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖a n‖ ≤ M * (n : ℝ) ^ 2 := by
  have hnorm : Summable (fun n : ℕ ↦ ‖LSeries.term a 2 n‖) := h2.norm
  refine ⟨∑' k : ℕ, ‖LSeries.term a 2 k‖, tsum_nonneg (fun _ ↦ norm_nonneg _), fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha0]
  · have hle : ‖LSeries.term a 2 n‖ ≤ ∑' k : ℕ, ‖LSeries.term a 2 k‖ :=
      hnorm.le_tsum n (fun _ _ ↦ norm_nonneg _)
    rw [LSeries.norm_term_eq, if_neg hn] at hle
    have hre : (2 : ℂ).re = 2 := by norm_num
    rw [hre, Real.rpow_two] at hle
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      positivity
    exact (div_le_iff₀ hpos).mp hle

private lemma continuousOn_expSeries {a : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ M * (n : ℝ) ^ 2) :
    ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  set δ : ℝ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀_pos
  have hcont_Ici : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ))
      (Ici δ) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ M * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * δ)))
      ?_ ((summable_sq_mul_exp_neg hδ).mul_left M) ?_
    · intro n
      fun_prop
    · intro n t ht
      have hnt : -(n : ℝ) * t ≤ -(n : ℝ) * δ := by
        have ht' : δ ≤ t := ht
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        ‖a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖ = ‖a n‖ * Real.exp (-(n : ℝ) * t) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ (M * (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * δ) := by
          exact mul_le_mul (ha n) (Real.exp_le_exp.mpr hnt) (Real.exp_pos _).le (by positivity)
        _ = M * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * δ)) := by ring
  exact (hcont_Ici.continuousAt (Ici_mem_nhds (by dsimp [δ]; linarith))).continuousWithinAt

private lemma isBigO_expSeries_atTop {a : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M) (ha0 : a 0 = 0)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ M * (n : ℝ) ^ 2) :
    (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)) =O[atTop]
      (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t)) := by
  let u : ℕ → ℝ := fun n ↦ M * Real.exp 1 * ((n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * 1))
  have hu : Summable u := (summable_sq_mul_exp_neg one_pos).mul_left (M * Real.exp 1)
  refine Asymptotics.IsBigO.of_bound (∑' n : ℕ, u n) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hbound : ∀ n : ℕ,
      ‖a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖ ≤ u n * Real.exp (-(1 : ℝ) * t) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ha0, zero_mul, norm_zero]
      dsimp [u]
      positivity
    · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
      have hexp_le : -(n : ℝ) * t ≤ -(n : ℝ) * 1 + 1 + -(1 : ℝ) * t := by nlinarith
      calc
        ‖a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖ = ‖a n‖ * Real.exp (-(n : ℝ) * t) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ (M * (n : ℝ) ^ 2) * Real.exp (-(n : ℝ) * 1 + 1 + -(1 : ℝ) * t) := by
          exact mul_le_mul (ha n) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
        _ = u n * Real.exp (-(1 : ℝ) * t) := by
          dsimp [u]
          rw [Real.exp_add, Real.exp_add]
          ring
  have hsum_t : Summable (fun n : ℕ ↦ ‖a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖) :=
    (hu.mul_right (Real.exp (-(1 : ℝ) * t))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  calc
    ‖∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖
        ≤ ∑' n : ℕ, ‖a n * (Real.exp (-(n : ℝ) * t) : ℂ)‖ := norm_tsum_le_tsum_norm hsum_t
    _ ≤ ∑' n : ℕ, u n * Real.exp (-(1 : ℝ) * t) :=
        hsum_t.tsum_le_tsum hbound (hu.mul_right _)
    _ = (∑' n : ℕ, u n) * Real.exp (-(1 : ℝ) * t) := tsum_mul_right
    _ = (∑' n : ℕ, u n) * ‖Real.exp (-(1 : ℝ) * t)‖ := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma mellin_expSeries_eq {a : ℕ → ℂ} (ha0 : a 0 = 0) {z : ℂ} (hz : 0 < z.re)
    (hsum : LSeriesSummable a z) :
    mellin (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)) z * (Complex.Gamma z)⁻¹ =
      LSeries a z := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (z - 1) * (a n * (Real.exp (-(n : ℝ) * t) : ℂ))
  have hmc_base : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) z := by
    rw [MellinConvergent]
    refine (Complex.GammaIntegral_convergent hz).congr_fun ?_ measurableSet_Ioi
    intro t _
    simp [mul_comm]
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = 0 := by ext t; simp [F, ha0]
      rw [this]
      exact integrable_zero _ _ _
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hscaled : MellinConvergent (fun t : ℝ ↦ a n * (Real.exp (-((n : ℝ) * t)) : ℂ)) z := by
        have h1 := ((MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ))
          (s := z) hn_pos).mpr hmc_base).const_smul (a n)
        simpa only [smul_eq_mul] using h1
      refine hscaled.congr_fun ?_ measurableSet_Ioi
      intro t _
      simp only [F, smul_eq_mul, neg_mul]
  have hF_norm : ∀ n : ℕ, ∫ t, ‖F n t‖ ∂μ = ‖LSeries.term a z n‖ * Real.Gamma z.re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, ha0]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcongr : ∫ t in Ioi (0 : ℝ), ‖F n t‖ =
          ∫ t in Ioi (0 : ℝ), ‖a n‖ * (t ^ (z.re - 1) * Real.exp (-((n : ℝ) * t))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := ht
        simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, sub_re, one_re,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
        ring
      change ∫ t in Ioi (0 : ℝ), ‖F n t‖ = _
      rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hz hn_pos,
        one_div, Real.inv_rpow hn_pos.le, LSeries.norm_term_eq, if_neg hn, div_eq_mul_inv]
      ring
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t, ‖F n t‖ ∂μ) := by
    simp_rw [hF_norm]
    exact hsum.norm.mul_right (Real.Gamma z.re)
  have hF_eval : ∀ n : ℕ, ∫ t, F n t ∂μ = LSeries.term a z n * Complex.Gamma z := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, ha0]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcongr : ∫ t in Ioi (0 : ℝ), F n t =
          ∫ t in Ioi (0 : ℝ), a n * ((t : ℂ) ^ (z - 1) * Complex.exp (-((n : ℝ) * (t : ℂ)))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [F, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
        ring
      have hinv : (1 / ((n : ℝ) : ℂ)) ^ z = ((n : ℂ) ^ z)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← Complex.ofReal_natCast n, ← Complex.ofReal_one, ← Complex.ofReal_div,
          ← Complex.mul_cpow_ofReal_nonneg (one_div_nonneg.mpr hn_pos.le) hn_pos.le,
          ← Complex.ofReal_mul, one_div_mul_cancel hn_pos.ne', Complex.ofReal_one, Complex.one_cpow]
      change ∫ t in Ioi (0 : ℝ), F n t = _
      rw [hcongr, integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hz hn_pos,
        hinv, LSeries.term_of_ne_zero hn, div_eq_mul_inv]
      ring
  have hmellin :
      mellin (fun t : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)) z =
        LSeries a z * Complex.Gamma z := by
    unfold mellin
    have hfun : (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • ∑' n : ℕ, a n * (Real.exp (-(n : ℝ) * t) : ℂ)) =
        (fun t : ℝ ↦ ∑' n : ℕ, F n t) := by
      ext t
      simp only [smul_eq_mul, F, tsum_mul_left]
    rw [hfun]
    change ∫ t, ∑' n : ℕ, F n t ∂μ = _
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    simp_rw [hF_eval]
    rw [tsum_mul_right, LSeries]
  rw [hmellin, mul_inv_cancel_right₀ (Complex.Gamma_ne_zero_of_re_pos hz)]

theorem h2_of_abscissa_le_three_halves
    {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (habs : LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ (3 / 2 : ℝ)) :
    let f := fun t : ℝ ↦
      ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ)
    LocallyIntegrableOn f (Ioi 0) ∧
      (f =O[atTop] (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t))) ∧
      ∀ z : ℂ, 3 / 2 < z.re → mellin f z * (Complex.Gamma z)⁻¹ = E.LSeries z := by
  have ha0 : ((E.LFunction 0 : ℤ) : ℂ) = 0 := by simp
  have h2 : LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) 2 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (habs.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num)))
  obtain ⟨M, hM, ha⟩ := coeff_bound_of_LSeriesSummable_two ha0 h2
  refine ⟨(continuousOn_expSeries hM ha).locallyIntegrableOn measurableSet_Ioi,
    isBigO_expSeries_atTop hM ha0 ha, fun z hz ↦ ?_⟩
  have hsum_z : LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) z :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (habs.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  exact mellin_expSeries_eq ha0 (by linarith) hsum_z

end MellinLSeriesBridge

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H1_R2.H2 := by
  intro K _ _ _ E _
  exact MellinLSeriesBridge.h2_of_abscissa_le_three_halves E
    (TeamCodexDirichlet.abscissa_le_three_halves_of_hasse
      (fun _ _ _ hchar hq W _ ↦ TeamClaudeStepanov.stepanov_hasse_bound hchar hq W) E)
