import OMAReductions.R_Erdos30_erdos_30_R4_H1_R2
import Mathlib

-- Credit: @granaria
-- Adapted Wiener-Ikehara and zeta non-vanishing from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos30.erdos_30.variants.isEquivalent_sqrt.lean (via LTS Wiki)
-- Original authors: @ldy985 and PrimeNumberTheoremAnd contributors Alex Kontorovich, Terence Tao, et al.
-- Fourier argument also inspired by Erdos30.erdos_30.variants.singer.lean
-- and Mathlib WienerIkehara, PrimeNumberTheoremAnd contributors, Apache 2.0.
-- Checked by lake env lean --stdin -DwarningAsError=false with the reduction
-- source inline because its compiled module was absent in the read-only workspace.
-- The audit returned only propext, Classical.choice and Quot.sound.
-- Read-only access also prevented saving the Obsidian session log.
namespace ShortMu
noncomputable section
open Filter Topology ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

lemma swapSum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ Ioc 0 N, ∑ p ∈ m.divisorsAntidiagonal, f p.1 p.2) =
    ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 (N/d), f d k := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2.1,p.2.2⟩) (fun p _ => ⟨p.1*p.2,p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m,d,k⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hp,hl⟩,rfl,_⟩ := h
    have hd := Nat.pos_of_mul_pos_right hp
    have hk := Nat.pos_of_mul_pos_left hp
    exact ⟨⟨hd,(Nat.le_mul_of_pos_right d hk).trans hl⟩,hk,
      (Nat.le_div_iff_mul_le hd).2 (by rwa [mul_comm])⟩
  · rintro ⟨d,k⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisorsAntidiagonal] at h ⊢
    have hp := Nat.mul_pos h.1.1 h.2.1
    exact ⟨⟨hp,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h.1.1).1 h.2.2⟩,trivial,hp.ne'⟩
  · rintro ⟨m,d,k⟩ h
    have he : d*k=m := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    subst m
    rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

def B (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, (μ d : ℝ) / d

lemma mu_le (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (@abs_moebius_le_one d)

lemma bound (n : ℕ) : |B n| ≤ 2 := by
  by_cases hn : n = 0
  · simp [hn,B]
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have E := swapSum n (fun d _ => (μ d : ℝ))
  have e (m : ℕ) : (∑ p ∈ m.divisorsAntidiagonal, (μ p.1 : ℝ)) = if m = 1 then 1 else 0 := by
    rw [Nat.sum_divisorsAntidiagonal (fun d _ => (μ d : ℝ)), ← Int.cast_sum,
      ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    simp
  simp only [e, sum_ite_eq', sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at E
  have h : |(n : ℝ) * B n - 1| ≤ n := by
    unfold B
    rw [mul_sum, show (1 : ℝ) = _ from (by simpa [Nat.one_le_iff_ne_zero,hn] using E :
      (1 : ℝ) = ∑ d ∈ Ioc 0 n, ((n/d : ℕ) : ℝ) * μ d), ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans (by simp))
    intro d hd
    rw [show (n:ℝ)*((μ d:ℝ)/d) - ((n/d:ℕ):ℝ)*μ d =
      (n/(d:ℝ) - ((n/d:ℕ):ℝ))*μ d by ring, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (by
      have hh : ⌊(n:ℝ)/d⌋₊ = n/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
      rw [← hh, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
      linarith [Nat.lt_floor_add_one ((n:ℝ)/d)] : |(n:ℝ)/d - ((n/d:ℕ):ℝ)| ≤ 1)
      (abs_nonneg _)) (by simpa using mu_le d)
  rw [abs_le] at h ⊢
  constructor <;> nlinarith

open MeasureTheory Complex FourierTransform
open scoped ContDiff
def A (x : ℝ) : ℂ := B ⌊Real.exp x⌋₊

lemma meas : Measurable A := by
  unfold A
  exact (measurable_of_countable (fun n => (B n : ℂ))).comp (by fun_prop)

lemma bd (x : ℝ) : ‖A x‖ ≤ 2 := by simpa [A] using bound ⌊Real.exp x⌋₊

noncomputable def G (s : ℂ) :=
  (Function.update (fun z : ℂ => (z-1)*riemannZeta z) 1 1 s)⁻¹

lemma cont : ContinuousOn G {s | 1 ≤ s.re} := by
  intro s hs
  unfold G
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.inv₀
  · by_cases h : s = 1
    · subst s
      exact continuousAt_update_same.mpr riemannZeta_residue_one
    apply ContinuousAt.congr (f := fun z : ℂ => (z-1)*riemannZeta z)
    · exact (continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta h).continuousAt
    · filter_upwards [eventually_ne_nhds h] with z hz
      rw [Function.update_of_ne hz]
  · by_cases h : s = 1
    · simp [h]
    rw [Function.update_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)

lemma lap (z : ℂ) (hz : 0 < z.re) :
    (∫ x in Set.Ioi (0:ℝ), A x * cexp (-z*x)) = G (z+1) := by
  let f (n : ℕ) := (μ n : ℂ) / n
  have E (n : ℕ) : ∑ k ∈ Icc 1 n, f k = (B n : ℂ) := by
    rw [show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff]]
    simp [B,f]
  have hs : 1 < (z+1).re := by simpa
  have e : LSeries.term f z = LSeries.term (fun n => (μ n : ℂ)) (z+1) := by
    ext1 n
    by_cases h : n = 0
    · simp [h]
    simp [h,f,cpow_add _ _ (by exact_mod_cast h : (n:ℂ) ≠ 0),div_div, mul_comm]
  have H := LSeries_eq_mul_integral f (r := 0) le_rfl hz
    (by unfold LSeriesSummable; rw [e]; exact LSeriesSummable_moebius_iff.mpr hs)
    (Asymptotics.isBigO_iff.mpr ⟨2, Eventually.of_forall fun n => by simpa [E] using bound n⟩)
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi] at H
  have eq (x : ℝ) : Real.exp x • ((∑ k ∈ Icc 1 ⌊Real.exp x⌋₊, f k) *
      (Real.exp x : ℂ) ^ (-(z+1))) = A x * cexp (-z*x) := by
    rw [E,Complex.real_smul,cpow_def_of_ne_zero (by simp), ← ofReal_log (Real.exp_pos _).le,
      Real.log_exp, ofReal_exp, mul_left_comm, ← Complex.exp_add]
    unfold A
    congr 2
    ring
  simp_rw [eq] at H
  have K := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs, ← show LSeries f z = LSeries (fun n => (μ n : ℂ)) (z+1) from congrArg tsum e,H] at K
  have ne : z+1 ≠ 1 := fun h => by rw [h] at hs; simp at hs
  rw [G,Function.update_of_ne ne,add_sub_cancel_right]
  exact eq_inv_of_mul_eq_one_left (by linear_combination K)

def Z (r σ t : ℝ) : ℂ := σ - ↑(-2 * Real.pi * t * r) * I
@[simp] lemma zr (r σ t : ℝ) : (Z r σ t).re = σ := by simp [Z]

open SchwartzMap in
lemma smooth (p : 𝓢(ℝ,ℂ)) (hp : HasCompactSupport p) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun y : ℝ => ∫ x : ℝ, A x * 𝓕 p (r*(x-y))) atTop (𝓝 0) := by
  let R (σ y : ℝ) := ∫ t : ℝ, cexp (↑(-2 * Real.pi * t * (-(r*y))) * I) *
    (G (Z r σ t + 1) * p t)
  have lim : Tendsto (R 0) atTop (𝓝 0) := by
    have H := (Real.zero_at_infty_fourier (fun t => G (Z r 0 t + 1) * p t)).comp
      ((tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hr)).mono_right atBot_le_cocompact)
    simpa only [Function.comp_def, id_eq,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul] using H
  refine lim.congr (fun y => ?_)
  have hR : Tendsto (fun σ => R σ y) (𝓝[>] 0) (𝓝 (R 0 y)) := by
    have C : ContinuousOn (fun σ => R σ y) (Set.Ici 0) := by
      refine continuousOn_integral_of_compact_support hp.isCompact ?_ fun σ t _ ht => by
        simp [image_eq_zero_of_notMem_tsupport ht]
      apply ContinuousOn.mul (by have := meas; fun_prop)
      refine (cont.comp (by unfold Z; fun_prop) ?_).mul (by have := meas; fun_prop)
      intro a ha
      simpa using ha.1
    exact (C 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  let L (σ x : ℝ) := A x * cexp (-↑σ * x) * 𝓕 p (r*(x-y))
  have eq (σ : ℝ) (hσ : 0 < σ) : (∫ x in Set.Ioi (0:ℝ), L σ x) = R σ y := by
    calc
      _ = ∫ x in Set.Ioi (0:ℝ), ∫ t : ℝ, A x * cexp (-↑σ * x) *
          (cexp (↑(-2 * Real.pi * t * (r*(x-y))) * I) * p t) := by
        simp_rw [L,fourier_coe,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul,integral_const_mul]
      _ = ∫ t : ℝ, ∫ x in Set.Ioi (0:ℝ), _ := by
        rw [integral_integral_swap]
        refine (Integrable.mul_prod ((exp_neg_integrableOn_Ioi 0 hσ).const_mul 2)
          p.integrable.norm).mono' (by have := meas; fun_prop) (.of_forall fun ⟨x,t⟩ => ?_)
        dsimp [Function.uncurry]
        simp only [norm_mul,Complex.norm_exp,neg_re, mul_re, ofReal_re, ofReal_im,
          neg_im, I_re,I_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
        gcongr
        exact bd x
      _ = _ := by
        unfold R
        congr with t
        rw [← lap _ (by simpa using hσ), ← integral_mul_const, ← integral_const_mul]
        congr with x
        have h : -(↑σ:ℂ)*x + ↑(-2 * Real.pi * t * (r*(x-y))) * I =
            ↑(-2 * Real.pi * t * (-(r*y))) * I + -Z r σ t*x := by unfold Z; push_cast; ring
        have e := congrArg Complex.exp h
        rw [Complex.exp_add,Complex.exp_add] at e
        linear_combination A x * p t * e
  have lt : Tendsto (fun σ => ∫ x in Set.Ioi (0:ℝ), L σ x) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioi (0:ℝ), A x * 𝓕 p (r*(x-y)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * ‖𝓕 p (r*(x-y))‖)
      (.of_forall fun _ => by have := meas; unfold L; fun_prop) ?_
      ((((𝓕 p).integrable.comp_mul_left' hr.ne').comp_sub_right y).norm.const_mul 2).integrableOn ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [L,norm_mul,Complex.norm_exp,mul_re,neg_re,ofReal_re,neg_im,ofReal_im,
        neg_zero,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (le_of_lt hσ)) (le_of_lt hx)))).trans (bd x)) (norm_nonneg _)
    · apply Eventually.of_forall
      intro x
      have u : Continuous (fun σ => L σ x) := by have := meas; unfold L; fun_prop
      simpa [L] using (u.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have ee : (fun σ => R σ y) =ᶠ[𝓝[>] (0:ℝ)] (fun σ => ∫ x in Set.Ioi (0:ℝ), L σ x) :=
    eventually_mem_nhdsWithin.mono fun σ h => (eq σ h).symm
  rw [tendsto_nhds_unique (hR.congr' ee) lt,
    ← integral_Ici_eq_integral_Ioi]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : Real.exp x < 1 := Real.exp_lt_one_iff.mpr (lt_of_not_ge hx)
  simp [A,B,Nat.floor_eq_zero.mpr h]

lemma oscAux (x y : ℝ) (h : x ≤ y) :
    ‖A y - A x‖ ≤ Real.exp (y-x) - 1 + (Real.exp x)⁻¹ := by
  let m := ⌊Real.exp x⌋₊
  let n := ⌊Real.exp y⌋₊
  have hmn : m ≤ n := Nat.floor_mono (Real.exp_le_exp.mpr h)
  have ss : Ioc 0 m ⊆ Ioc 0 n := Ioc_subset_Ioc_right hmn
  change ‖(B n : ℂ) - B m‖ ≤ _
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs,B,B,← sum_sdiff_eq_sub ss]
  have e : Ioc 0 n \ Ioc 0 m = Ioc m n := by ext; simp; omega
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (Real.exp x)⁻¹) ?_).trans ?_)
  · intro d hd
    have H := (Nat.floor_lt (Real.exp_pos x).le).mp (mem_Ioc.mp hd).1
    rw [abs_div,abs_of_pos ((Real.exp_pos x).trans H), ← one_div]
    exact div_le_div₀ zero_le_one (mu_le d) (Real.exp_pos x) H.le
  · rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub hmn,Real.exp_sub]
    have h1 : (n:ℝ) ≤ Real.exp y := Nat.floor_le (Real.exp_pos _).le
    have h2 : Real.exp x < m + (1:ℝ) := Nat.lt_floor_add_one _
    field_simp
    linarith

lemma osc {y u : ℕ → ℝ} (hy : Tendsto y atTop atTop) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => A (u n + y n) - A (y n)) atTop (𝓝 0) := by
  have H : Tendsto (fun n => min (u n + y n) (y n)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(hu.add_atTop hy).eventually (eventually_ge_atTop b),hy.eventually (eventually_ge_atTop b)] with n a c using le_min a c
  have l := (hu.abs.rexp.sub (tendsto_const_nhds (x := (1:ℝ)))).add
    (Real.tendsto_exp_atTop.comp H).inv_tendsto_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using l :
    Tendsto (fun n => Real.exp |u n| - 1 + (Real.exp (min (u n + y n) (y n)))⁻¹) atTop (𝓝 0))
  intro n
  rcases le_total 0 (u n) with h|h
  · rw [min_eq_right (by linarith), abs_of_nonneg h]
    simpa using oscAux (y n) (u n+y n) (by linarith)
  · rw [min_eq_left (by linarith), abs_of_nonpos h, norm_sub_rev]
    simpa using oscAux (u n+y n) (y n) (by linarith)

open SchwartzMap in
lemma small : ∀ᶠ y : ℝ in atTop, ‖A y‖ ≤ 1/128 := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,one_lt_two⟩
  have hb : HasCompactSupport (fun t => (b t : ℂ)) := b.hasCompactSupport.comp_left ofReal_zero
  have hc : ContDiff ℝ ∞ (fun t => (b t : ℂ)) := ofRealCLM.contDiff.comp b.contDiff
  let p := hb.toSchwartzMap hc
  let q := 𝓕 p
  have hq : (∫ t, q t) = 1 := by
    have e : (𝓕⁻ q) 0 = 1 := by
      rw [show 𝓕⁻ q = p from fourierInv_fourier_eq p]
      change (b 0 : ℂ) = 1
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), ofReal_one]
    simpa [fourierInv_coe, Real.fourierInv_eq] using e
  let S (r y : ℝ) := ∫ t : ℝ, A (t/r+y) * q t
  have lim (r : ℝ) (hr : 0 < r) : Tendsto (S r) atTop (𝓝 0) := by
    have h := (smooth p hb hr).const_smul r
    rw [smul_zero] at h
    refine h.congr fun y => ?_
    have e := Measure.integral_comp_mul_left (fun t => A (t/r+y) * q t) r
    rw [← integral_sub_right_eq_self (fun x => A x * 𝓕 p (r*(x-y))) (-y)]
    simp only [sub_neg_eq_add,add_sub_cancel_right]
    simp only [mul_div_cancel_left₀ _ hr.ne',abs_of_pos (inv_pos.mpr hr)] at e
    unfold S
    rw [e,smul_inv_smul₀ hr.ne']
  by_contra bad
  have H (n : ℕ) : ∃ y : ℝ, n ≤ y ∧ 1/128 < ‖A y‖ ∧ ‖S (n+1) y‖ < 1/256 := by
    have h := (lim (n+1) (by positivity)).norm
    rw [norm_zero] at h
    obtain ⟨y,h1,h2,h3⟩ := ((show ∃ᶠ y in atTop, ¬ ‖A y‖ ≤ 1/128 from not_eventually.mp bad).and_eventually
      ((eventually_ge_atTop (n:ℝ)).and (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/256))))).exists
    exact ⟨y,h2,lt_of_not_ge h1,h3⟩
  choose y hy ha hs using H
  have yt := tendsto_atTop_mono hy tendsto_natCast_atTop_atTop
  let f (n : ℕ) (t : ℝ) := (A (t/(n+1:ℝ)+y n) - A (y n))*q t
  have t : Tendsto (fun n => ∫ t, f n t) atTop (𝓝 (∫ _ : ℝ, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => 4 * ‖q t‖)
      (.of_forall fun _ => by have := meas; unfold f; apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun n => .of_forall fun t => ?_)
      (q.integrable.norm.const_mul 4) (.of_forall fun t => ?_)
    · unfold f
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        ((add_le_add (bd _) (bd _)).trans (by norm_num))) (norm_nonneg _)
    · simpa [f] using (osc yt ((tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (g := fun n => (n:ℝ)+1) (fun n => by simp) tendsto_natCast_atTop_atTop).const_div_atTop t)).mul_const (q t)
  rw [integral_zero] at t
  have tn := t.norm
  rw [norm_zero] at tn
  obtain ⟨n,hn⟩ := (tn.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/256))).exists
  change ‖∫ t, f n t‖ < 1/256 at hn
  have hi : Integrable (fun t => A (t/(n+1:ℝ)+y n)*q t) :=
    (q.integrable.norm.const_mul 2).mono' (by have := meas; apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun t => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bd _) (norm_nonneg _))
  simp only [f,sub_mul,integral_sub hi (q.integrable.const_mul _),integral_const_mul,hq,mul_one] at hn
  change ‖S (n+1) (y n) - A (y n)‖ < 1/256 at hn
  linarith [ha n,hs n,norm_sub_norm_le (A (y n)) (S (n+1) (y n)),norm_sub_rev (A (y n)) (S (n+1) (y n))]

def P (x : ℝ) := x * (Real.log x - 1)
def L (n : ℕ) := ∑ k ∈ Ioc 0 n, Real.log k

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)*Real.log x ≤ P y - P x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne',le_sub_iff_add_le,le_div_iff₀ hy] at h
  unfold P
  linarith

lemma step (n : ℕ) (hn : 1 ≤ n) :
    P n ≤ L n ∧ L n ≤ P n + 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [L,P]
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by positivity
    have e : L (n+1) = L n + Real.log (n+1:ℝ) := by
      simp only [L,sum_Ioc_succ_top (Nat.zero_le n),Nat.cast_add,Nat.cast_one]
    rw [e,Nat.cast_succ]
    have hq : (0:ℝ) < n+1 := by positivity
    constructor <;> linarith [tangent hp hq,tangent hq hp]

lemma approx {x N : ℝ} (hx : 0 < x) (hl : x ≤ N) (hn : 1 ≤ N) :
    |L ⌊x⌋₊ - P x| ≤ 1 + Real.log N := by
  have ho := Real.log_nonneg hn
  by_cases h : 1 ≤ x
  · have hm := Nat.floor_pos.mpr h
    have hp : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hm
    have hq := zero_lt_one.trans_le hp
    have hf := Nat.floor_le hx.le
    have hs := step _ hm
    rw [abs_le]
    constructor
    · nlinarith [tangent hx hq, Real.log_le_log hx hl,
        mul_le_mul_of_nonneg_right (show x - ⌊x⌋₊ ≤ (1:ℝ) by linarith [Nat.lt_floor_add_one x])
          (Real.log_nonneg h)]
    · linarith [tangent hq hx,Real.log_le_log hq (hf.trans hl),
        mul_nonneg (sub_nonneg.mpr hf) (Real.log_nonneg hp)]
  · have t := tangent zero_lt_one hx
    simp only [P,Real.log_one] at t
    rw [Nat.floor_eq_zero.mpr (lt_of_not_ge h),show L 0 = 0 by simp [L],P,abs_le]
    constructor <;> nlinarith [Real.log_le_sub_one_of_pos hx]

def C (D : ℕ) := ∑ d ∈ Ioc 0 D, (μ d : ℝ) / d * (Real.log d + 1)
def F (M : ArithmeticFunction ℝ) (x : ℝ) :=
  ∑ m ∈ Ioc 0 ⌊x⌋₊, (M * ArithmeticFunction.log) m

lemma prefixBound {D : ℕ} (M : ArithmeticFunction ℝ)
    (hm : ∀ d : ℕ, M d = if d ≤ D then (μ d : ℝ) else 0)
    {x N : ℝ} (hx : 0 < x) (hl : x ≤ N) (hn : 1 ≤ N) :
    |F M x - (x * Real.log x * B D - x * C D)| ≤ D * (1 + Real.log N) := by
  have e : F M x = ∑ d ∈ Ioc 0 D, (μ d : ℝ) * L ⌊x/d⌋₊ := by
    simp only [F,ArithmeticFunction.mul_apply,ArithmeticFunction.log_apply]
    rw [swapSum _ (fun d k => M d * Real.log k)]
    simp_rw [← mul_sum, Nat.floor_div_natCast]
    let f (d : ℕ) := M d * L (⌊x⌋₊/d)
    trans ∑ d ∈ Ioc 0 (max ⌊x⌋₊ D), f d
    · refine sum_subset (Ioc_subset_Ioc_right (le_max_left _ _)) ?_
      intro d hd h
      have hh : ⌊x⌋₊ < d := lt_of_not_ge fun a => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,a⟩)
      simp [Nat.div_eq_of_lt hh]
    · symm
      trans ∑ d ∈ Ioc 0 D, f d
      · exact sum_congr rfl fun d hd => by unfold f; rw [hm,if_pos (mem_Ioc.mp hd).2]
      refine sum_subset (Ioc_subset_Ioc_right (le_max_right _ _)) ?_
      intro d hd h
      have hh : ¬d ≤ D := fun a => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,a⟩)
      simp [f,hm,hh]
  rw [e,B,C,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1 + Real.log N) ?_).trans (by simp [mul_add]))
  intro d hd
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast (mem_Ioc.mp hd).1
  have hp := zero_lt_one.trans_le h1
  have a := approx (div_pos hx hp) ((div_le_self hx.le h1).trans hl) hn
  trans |(μ d:ℝ) * (L ⌊x/d⌋₊ - P (x/d))|
  · apply le_of_eq
    congr 1
    rw [P,Real.log_div hx.ne' hp.ne']
    ring
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (mu_le d) (abs_nonneg _)).trans (by simpa using a)

lemma combine {D : ℕ} (M : ArithmeticFunction ℝ)
    (hm : ∀ d : ℕ, M d = if d ≤ D then (μ d : ℝ) else 0)
    {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hl : h < x)
    (hb : |B D| ≤ 1/128) (he : D * (1 + Real.log x) ≤ h/256) :
    h/x * F M x ≤ F M x - F M (x-h) + h/64 := by
  have hp := zero_lt_one.trans_le hx
  have hy := sub_pos.mpr hl
  have lo := (abs_le.mp ((prefixBound M hm hp le_rfl hx).trans he)).1
  have hi := (abs_le.mp ((prefixBound M hm hy (sub_le_self x hh.le) hx).trans he)).2
  have t := mul_le_mul_of_nonneg_left lo (div_pos hy hp).le
  have u : (x-h)/x * (x * Real.log x * B D - x * C D) =
      (x-h) * Real.log x * B D - (x-h) * C D := by field_simp
  rw [mul_sub,u] at t
  have v := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr (sub_le_self x hh.le))
    (show 0 ≤ h/256 by positivity)
  have w := Real.log_le_sub_one_of_pos (div_pos hp hy)
  rw [Real.log_div hp.ne' hy.ne',le_sub_iff_add_le,le_div_iff₀ hy] at w
  have q := mul_le_mul_of_nonneg_left (abs_le.mp hb).1
    (mul_nonneg hy.le (sub_nonneg.mpr (Real.log_le_log hy (sub_le_self x hh.le))))
  rw [sub_div,div_self hp.ne'] at t v
  linarith only [t,v,w,q,hi]

end
end ShortMu

open ShortMu Filter
open scoped ArithmeticFunction.Moebius

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R4_H1_R2.H1 := by
  have nt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have dt := tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/3)).comp nt)
  have bt := (Real.tendsto_log_atTop.comp (nt.comp dt)).eventually small
  have et := nt.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<23/120)).def
    (by norm_num : (0:ℝ)<1/512))
  unfold OMA.R_Erdos30_erdos_30_R4_H1_R2.H1
  filter_upwards [bt,et,nt.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp nt).eventually (eventually_ge_atTop 1)] with n hb he hn hg
  intro M hm
  let x := (n:ℝ)
  let D := ⌊x^((1:ℝ)/3)⌋₊
  change 1 < x at hn
  change 1 ≤ Real.log x at hg
  have hp := zero_lt_one.trans hn
  have hd : 0 < D := Nat.floor_pos.mpr (Real.one_le_rpow hn.le (by norm_num))
  have hs (d : ℕ) : d ≤ D ↔ d^3 ≤ n := by
    unfold D
    rw [Nat.le_floor_iff (by positivity),← Real.rpow_le_rpow_iff (by positivity) (by positivity)
      (by norm_num : (0:ℝ)<(↑(3:ℕ):ℝ)), ← Real.rpow_mul hp.le]
    rw [Real.rpow_natCast,show (1:ℝ)/3 * (↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    unfold x
    norm_cast
  have hh : x ^ ((21:ℝ)/40) < x := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num : (21:ℝ)/40 < 1)
  apply combine (D := D) M (fun d => by simp only [hm,hs]) hn.le (by positivity) hh
  · change ‖A (Real.log D)‖ ≤ 1/128 at hb
    simpa [A, Real.exp_log (by positivity : 0 < (D:ℝ))] using hb
  · change ‖Real.log x‖ ≤ 1/512 * ‖x ^ ((23:ℝ)/120)‖ at he
    rw [Real.norm_of_nonneg (Real.log_nonneg hn.le),Real.norm_of_nonneg (by positivity)] at he
    calc
      _ ≤ x^((1:ℝ)/3) * (2 * (1/512 * x^((23:ℝ)/120))) :=
        mul_le_mul (Nat.floor_le (by positivity)) (by linarith) (by linarith) (by positivity)
      _ = x^((21:ℝ)/40)/256 := by
        rw [show (21:ℝ)/40 = 1/3 + 23/120 by norm_num, Real.rpow_add hp]
        ring