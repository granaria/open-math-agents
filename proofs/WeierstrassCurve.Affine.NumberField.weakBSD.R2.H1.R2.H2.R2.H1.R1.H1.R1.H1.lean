import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.RingTheory.Noetherian.Basic

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2_H1_R1_H1_R1
-- Credit: @granaria
-- H1 := ∀ (N : ℕ),     let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)     0 < N → ∃ (d : ℕ) (f : Fin d → CuspForm Γ 2) (b : Fin d → ℕ → ℤ),       (∀ i n, (UpperHalfPlane.qExpansion 1 (f i)).coeff (n + 1) = (b i n : ℂ)) ∧       ∀ (g : CuspForm Γ 2) (c : ℕ → ℤ),         (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) →         ∃ x : Fin d → ℤ, ∀ n, c n = ∑ i, x i * b i n

namespace ModularFormIntegralQExpansion

open Complex UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass
  ModularFormClass CuspFormClass Matrix.SpecialLinearGroup OnePoint Filter

open scoped MatrixGroups ModularForm CongruenceSubgroup Pointwise Manifold

/-- If `f` is a modular form of strict period `1`, then its `q`-expansion at period `N > 0` has
`(N * k)`-th coefficient equal to the `k`-th coefficient of its `1`-periodic `q`-expansion, and
vanishes on indices not divisible by `N`. -/
private lemma qExpansion_nat_coeff {N : ℕ} (hN : 0 < N)
    {F : Type*} [FunLike F ℍ ℂ] {Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [ModularFormClass F Γ' k]
    (h1mem : (1 : ℝ) ∈ Γ'.strictPeriods) (f : F) (r : ℕ) :
    (qExpansion (N : ℝ) f).coeff r =
      if N ∣ r then (qExpansion 1 f).coeff (r / N) else 0 := by
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hper : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f h1mem
  have hperN : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) (N : ℝ) := by
    simpa [mul_one] using hper.nat_mul N
  have hhol : MDiff (f : ℍ → ℂ) := ModularFormClass.holo f
  have : Fact (IsCusp OnePoint.infty Γ') := ⟨Γ'.isCusp_of_mem_strictPeriods one_pos h1mem⟩
  have hbdd : IsBoundedAtImInfty (f : ℍ → ℂ) := ModularFormClass.bdd_at_infty f
  have hanalN : AnalyticAt ℂ (cuspFunction (N : ℝ) f) 0 :=
    analyticAt_cuspFunction_zero hNreal hperN hhol hbdd
  let c : ℕ → ℂ := fun m => if N ∣ m then (qExpansion 1 f).coeff (m / N) else 0
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ => c m • Function.Periodic.qParam (N : ℝ) τ ^ m) (f τ) := by
    intro τ
    have h1 := hasSum_qExpansion one_pos hper hhol hbdd τ
    have hqpow : ∀ j : ℕ,
        Function.Periodic.qParam (N : ℝ) τ ^ (N * j) = Function.Periodic.qParam 1 τ ^ j := by
      intro j
      rw [pow_mul]
      congr 1
      simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
      congr 1
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      push_cast
      field_simp [hNc]
    have hinj : Function.Injective (fun j : ℕ => N * j) := mul_right_injective₀ hN.ne'
    have hsupp : ∀ m ∉ Set.range (fun j : ℕ => N * j),
        c m • Function.Periodic.qParam (N : ℝ) τ ^ m = 0 := by
      intro m hm
      have hndvd : ¬ N ∣ m := fun ⟨j, hj⟩ => hm ⟨j, hj.symm⟩
      simp [c, hndvd]
    have heq : (fun m : ℕ => c m • Function.Periodic.qParam (N : ℝ) τ ^ m) ∘ (fun j : ℕ => N * j) =
        fun j : ℕ => (qExpansion 1 f).coeff j • Function.Periodic.qParam 1 τ ^ j := by
      funext j
      simp only [Function.comp_apply, c, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left j hN, hqpow j]
    rw [← hinj.hasSum_iff hsupp, heq]
    exact h1
  exact (qExpansion_coeff_unique f hNreal hanalN hsum r).symm

/-- `qExpansion` of a finite product of functions whose cusp functions are analytic at `0`. -/
private lemma qExpansion_finset_prod {ι : Type*} [DecidableEq ι] {h : ℝ} (s : Finset ι)
    (F : ι → ℍ → ℂ) (hanal : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) :
    AnalyticAt ℂ (cuspFunction h (∏ i ∈ s, F i)) 0 ∧
      qExpansion h (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion h (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp [qExpansion_one]⟩
    have h1 : cuspFunction h (1 : ℍ → ℂ) = 1 := by
      ext q
      rcases eq_or_ne q 0 with rfl | hq
      · simpa [cuspFunction, Function.Periodic.cuspFunction] using!
          (tendsto_const_nhds (x := (1 : ℂ))).limUnder_eq
      · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero h _ hq]
    rw [Finset.prod_empty, h1]
    exact analyticAt_const
  | insert a t ha ih =>
    have ha_anal : AnalyticAt ℂ (cuspFunction h (F a)) 0 := hanal a (Finset.mem_insert_self a t)
    have ⟨ht_anal, ht_eq⟩ := ih fun i hi => hanal i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [cuspFunction_mul ha_anal.continuousAt ht_anal.continuousAt]
      exact ha_anal.mul ht_anal
    · rw [qExpansion_mul ha_anal ht_anal, ht_eq]

/-- `Γ(N) ≤ Γ₀(N)`. -/
private lemma gamma_le_gamma0 (N : ℕ) :
    CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma0 N :=
  fun _ hg => (CongruenceSubgroup.Gamma_mem.mp hg).2.2.1

/-- For a cusp form `f ∈ S₂(Γ₀(N))` (`N > 0`) and any `g ∈ SL(2, ℤ)`, the translate `f ∣[2] g`
is a modular form of weight `2` for `Γ(N)`. -/
private noncomputable def translateGamma {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) 2) (g : SL(2, ℤ)) :
    ModularForm ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)) 2 where
  toFun := (f : ℍ → ℂ) ∣[(2 : ℤ)] g
  slash_action_eq' A hA := by
    rcases hA with ⟨γ, hγ, rfl⟩
    have hconj : g * γ * g⁻¹ ∈ CongruenceSubgroup.Gamma N :=
      (CongruenceSubgroup.Gamma_normal N).conj_mem γ hγ g
    have hconj0 : mapGL ℝ (g * γ * g⁻¹) ∈
        (CongruenceSubgroup.Gamma0 N).map (mapGL ℝ) :=
      ⟨g * γ * g⁻¹, gamma_le_gamma0 N hconj, rfl⟩
    have hmul : g * γ = (g * γ * g⁻¹) * g := by group
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] g) ∣[(2 : ℤ)] γ = (f : ℍ → ℂ) ∣[(2 : ℤ)] g
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul]
    have hinv : (f : ℍ → ℂ) ∣[(2 : ℤ)] (g * γ * g⁻¹) = (f : ℍ → ℂ) :=
      f.slash_action_eq' _ hconj0
    rw [hinv]
  holo' := (f.holo').slash 2 (mapGL ℝ g)
  bdd_at_cusps' {c} hc := by
    have hcSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isBoundedAt_iff_exists_SL2Z hcSL]
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
    refine ⟨γ, rfl, ?_⟩
    rw [← SlashAction.slash_mul]
    exact ModularFormClass.bdd_at_infty_slash f (g * γ)

/-- Sturm bound for `S₂(Γ₀(N))`: there is an explicit cutoff `B` depending only on `N` such that
any `f ∈ S₂(Γ₀(N))` whose `q`-expansion coefficients `a_k(f)` vanish for all `k ≤ B` is zero. -/
private lemma exists_sturm_bound_gamma0 (N : ℕ) (hN : 0 < N) :
    let Γ := (CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)
    ∃ B : ℕ, ∀ f : CuspForm Γ 2,
      (∀ k ≤ B, (qExpansion 1 f).coeff k = 0) → f = 0 := by
  classical
  dsimp only
  have : NeZero N := ⟨hN.ne'⟩
  let Γ₀ : Subgroup SL(2, ℤ) := CongruenceSubgroup.Gamma0 N
  let Γ : Subgroup (GL (Fin 2) ℝ) := Γ₀.map (mapGL ℝ)
  let ΓN : Subgroup (GL (Fin 2) ℝ) := (CongruenceSubgroup.Gamma N).map (mapGL ℝ)
  let ι := SL(2, ℤ) ⧸ Γ₀
  let _ : Fintype ι := Fintype.ofFinite ι
  let m : ℕ := Fintype.card ι
  let B : ℕ := (2 * m) / 12
  let q0 : ι := QuotientGroup.mk (s := Γ₀) 1
  let rep : ι → SL(2, ℤ) := fun q => if q = q0 then 1 else (Quotient.out q)⁻¹
  have hrep_one : rep q0 = 1 := if_pos rfl
  have hrep_mk : ∀ q : ι, QuotientGroup.mk (s := Γ₀) (rep q)⁻¹ = q := by
    intro q
    by_cases hq : q = q0
    · subst hq
      simp [rep, q0]
    · simp [rep, hq, Quotient.out_eq]
  refine ⟨B, fun f hf => ?_⟩
  -- Build the norm product F = ∏ q, (f ∣[2] rep q) as a level-1 modular form of weight 2m.
  let fFun : ι → ℍ → ℂ := fun q => (f : ℍ → ℂ) ∣[(2 : ℤ)] rep q
  let Ffun : ℍ → ℂ := ∏ q : ι, fFun q
  have hF_slash : ∀ A : SL(2, ℤ), Ffun ∣[((2 * m : ℕ) : ℤ)] A = Ffun := by
    intro A
    change Ffun ∣[((2 * m : ℕ) : ℤ)] (mapGL ℝ A) = Ffun
    have hwt : ((2 * m : ℕ) : ℤ) = (2 : ℤ) * (Finset.univ (α := ι)).card := by
      simp [m, Nat.cast_mul]
    rw [hwt, prod_slash]
    have hdet : |(mapGL ℝ A).det.val| = 1 := by
      rw [Matrix.SpecialLinearGroup.det_mapGL]
      simp
    rw [hdet, one_zpow, one_smul]
    let e : ι ≃ ι := MulAction.toPerm (A⁻¹ : SL(2, ℤ))
    have hstep : ∀ q : ι, fFun q ∣[(2 : ℤ)] (mapGL ℝ A) = fFun (e q) := by
      intro q
      have hmk : QuotientGroup.mk (s := Γ₀) (rep (e q))⁻¹ =
          QuotientGroup.mk (s := Γ₀) (A⁻¹ * (rep q)⁻¹) := by
        rw [hrep_mk (e q)]
        change A⁻¹ • q = _
        conv_lhs => rw [← hrep_mk q]
        rfl
      have hrel : rep (e q) * (A⁻¹ * (rep q)⁻¹) ∈ Γ₀ := by
        have := QuotientGroup.eq.mp hmk
        simpa using this
      have hγ : rep q * A * (rep (e q))⁻¹ ∈ Γ₀ := by
        have hinv := Γ₀.inv_mem hrel
        simpa [mul_assoc] using hinv
      have hmul : rep q * A = (rep q * A * (rep (e q))⁻¹) * rep (e q) := by group
      change ((f : ℍ → ℂ) ∣[(2 : ℤ)] rep q) ∣[(2 : ℤ)] A = (f : ℍ → ℂ) ∣[(2 : ℤ)] rep (e q)
      rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul]
      have hinvf : (f : ℍ → ℂ) ∣[(2 : ℤ)] (rep q * A * (rep (e q))⁻¹) = (f : ℍ → ℂ) :=
        f.slash_action_eq' _ ⟨_, hγ, rfl⟩
      rw [hinvf]
    calc
      ∏ q : ι, fFun q ∣[(2 : ℤ)] (mapGL ℝ A)
          = ∏ q : ι, fFun (e q) := Finset.prod_congr rfl fun q _ => hstep q
      _ = ∏ q : ι, fFun q := Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hF_bdd : IsBoundedAtImInfty Ffun :=
    BoundedAtFilter.prod (s := (Finset.univ : Finset ι)) fun q _ =>
      ModularFormClass.bdd_at_infty_slash f (rep q)
  let F : ModularForm 𝒮ℒ ((2 * m : ℕ) : ℤ) :=
    { toFun := Ffun
      slash_action_eq' := by
        rintro _ ⟨A, rfl⟩
        exact hF_slash A
      holo' := MDifferentiable.prod fun q _ => (f.holo').slash 2 (mapGL ℝ (rep q))
      bdd_at_cusps' := by
        intro c hc
        rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
        obtain ⟨A, rfl⟩ := isCusp_SL2Z_iff'.mp hc
        refine ⟨A, rfl, ?_⟩
        rw [hF_slash A]
        exact hF_bdd }
  -- Compute qExpansion N F as the product of qExpansion N (translateGamma f (rep q)).
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNmem : (N : ℝ) ∈ ΓN.strictPeriods := by
    change (N : ℝ) ∈ ((CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods)
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  have h1mem : (1 : ℝ) ∈ Γ.strictPeriods := by
    change (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods)
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  have h1memSL : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact AddSubgroup.mem_zmultiples _
  have hanal_each : ∀ q ∈ (Finset.univ : Finset ι),
      AnalyticAt ℂ (cuspFunction (N : ℝ) (fFun q)) 0 := fun q _ =>
    ModularFormClass.analyticAt_cuspFunction_zero (translateGamma f (rep q)) hNreal hNmem
  have hqProd : qExpansion (N : ℝ) (F : ℍ → ℂ) = ∏ q : ι, qExpansion (N : ℝ) (fFun q) :=
    (qExpansion_finset_prod (Finset.univ : Finset ι) fFun hanal_each).2
  -- Show qExpansion N f has order ≥ N * (B + 1).
  have hord_f : ((N * (B + 1) : ℕ) : ℕ∞) ≤ (qExpansion (N : ℝ) (f : ℍ → ℂ)).order := by
    apply PowerSeries.nat_le_order
    intro r hr
    rw [qExpansion_nat_coeff hN h1mem f r]
    split_ifs with hdvd
    · apply hf (r / N)
      have hlt : r / N < B + 1 := (Nat.div_lt_iff_lt_mul hN).mpr (by rwa [mul_comm])
      omega
    · rfl
  -- Hence qExpansion N F has order ≥ N * (B + 1).
  have hfFun_one : fFun q0 = (f : ℍ → ℂ) := by
    simp [fFun, hrep_one]
  have hord_F_N : ((N * (B + 1) : ℕ) : ℕ∞) ≤ (qExpansion (N : ℝ) (F : ℍ → ℂ)).order := by
    rw [hqProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q0), hfFun_one,
      PowerSeries.order_mul]
    exact le_trans hord_f le_self_add
  -- Hence qExpansion 1 F has order > B = (2 * m) / 12.
  have hord_F_1 : ((B : ℕ) : ℕ∞) < (qExpansion 1 F).order := by
    have hle : ((B + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 F).order := by
      apply PowerSeries.nat_le_order
      intro k hk
      have hNcoeff := qExpansion_nat_coeff hN h1memSL F (N * k)
      have hdiv : N ∣ N * k := dvd_mul_right N k
      simp only [hdiv, ↓reduceIte, Nat.mul_div_cancel_left k hN] at hNcoeff
      rw [← hNcoeff]
      apply PowerSeries.coeff_of_lt_order
      have hlt : N * k < N * (B + 1) := Nat.mul_lt_mul_of_pos_left hk hN
      exact lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hord_F_N
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self B)) hle
  -- Apply Mathlib's level-1 Sturm bound to conclude F = 0!
  have hF_zero : F = 0 := ModularForm.sturm_bound_levelOne_nat hord_F_1
  have hprod_zero : (∏ q : ι, qExpansion (N : ℝ) (fFun q)) = 0 := by
    rw [← hqProd, hF_zero]
    exact qExpansion_zero (N : ℝ)
  -- Since PowerSeries ℂ is a domain, some factor qExpansion N (fFun q) vanishes.
  obtain ⟨q, _, hq0⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
  have hf_tr_zero : translateGamma f (rep q) = 0 :=
    (ModularForm.qExpansion_eq_zero_iff hNreal hNmem (translateGamma f (rep q))).mp hq0
  have hslash0 : (f : ℍ → ℂ) ∣[(2 : ℤ)] rep q = 0 := congrArg (fun g : ModularForm ΓN 2 => (g : ℍ → ℂ)) hf_tr_zero
  have hcoe0 : (f : ℍ → ℂ) = 0 := (SlashAction.slash_eq_zero_iff (2 : ℤ) (rep q) (f : ℍ → ℂ)).mp hslash0
  exact DFunLike.ext' hcoe0

end ModularFormIntegralQExpansion

open UpperHalfPlane ModularForm CuspFormClass Matrix.SpecialLinearGroup

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  intro N
  dsimp only
  intro hN
  let Γ := (CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)
  have h1mem : (1 : ℝ) ∈ Γ.strictPeriods := by
    change (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods)
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨B, hB⟩ := ModularFormIntegralQExpansion.exists_sturm_bound_gamma0 N hN
  -- Define the ℤ-submodule M of integral q-expansion coefficient sequences of S₂(Γ₀(N)).
  let M : Submodule ℤ (ℕ → ℤ) :=
    { carrier := {c : ℕ → ℤ | ∃ g : CuspForm Γ 2, ∀ n, (qExpansion 1 g).coeff (n + 1) = (c n : ℂ)}
      zero_mem' := ⟨0, fun n => by simp [qExpansion_zero]⟩
      add_mem' := by
        rintro c₁ c₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨g₁ + g₂, fun n => ?_⟩
        change (qExpansion 1 (⇑g₁ + ⇑g₂)).coeff (n + 1) = ((c₁ n + c₂ n : ℤ) : ℂ)
        rw [ModularForm.qExpansion_add one_pos h1mem g₁ g₂, map_add, hg₁ n, hg₂ n, Int.cast_add]
      smul_mem' := by
        rintro r c ⟨g, hg⟩
        refine ⟨(r : ℂ) • g, fun n => ?_⟩
        change (qExpansion 1 ((r : ℂ) • ⇑g)).coeff (n + 1) = ((r * c n : ℤ) : ℂ)
        rw [ModularForm.qExpansion_smul one_pos h1mem (r : ℂ) g, PowerSeries.coeff_smul, hg n,
          smul_eq_mul, Int.cast_mul] }
  -- Truncation to Fin (B + 1) → ℤ is injective on M by the Sturm bound.
  let trunc : M →ₗ[ℤ] (Fin (B + 1) → ℤ) :=
    { toFun := fun c i => c.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htrunc_inj : Function.Injective trunc := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, g, hg⟩ hzero
    have hg0 : g = 0 := by
      apply hB g
      intro k hk
      cases k with
      | zero => exact CuspFormClass.qExpansion_coeff_zero g one_pos h1mem
      | succ j =>
        have hj : j < B + 1 := by omega
        have hc0 : c j = 0 := congrFun hzero ⟨j, hj⟩
        rw [hg j, hc0, Int.cast_zero]
    ext n
    have hcn : (c n : ℂ) = 0 := by
      rw [← hg n, hg0]
      simp [qExpansion_zero]
    exact Int.cast_eq_zero.mp hcn
  have hnoeth : IsNoetherian ℤ M := isNoetherian_of_injective trunc htrunc_inj
  obtain ⟨s, hs⟩ := hnoeth.noetherian (⊤ : Submodule ℤ M)
  let e : Fin s.card ≃ s := s.equivFin.symm
  let d : ℕ := s.card
  let b : Fin d → ℕ → ℤ := fun i => (e i).1.1
  let f : Fin d → CuspForm Γ 2 := fun i => Classical.choose (e i).1.2
  refine ⟨d, f, b, fun i n => Classical.choose_spec (e i).1.2 n, fun g c hg => ?_⟩
  have hmem : (⟨c, g, hg⟩ : M) ∈ Submodule.span ℤ (s : Set M) := by
    rw [hs]
    trivial
  rw [Submodule.mem_span_finset] at hmem
  obtain ⟨a, _, ha⟩ := hmem
  refine ⟨fun i => a (e i).1, fun n => ?_⟩
  have hsum_M : ∑ i : Fin d, a (e i).1 • (e i).1 = (⟨c, g, hg⟩ : M) := by
    rw [← ha]
    calc
      ∑ i : Fin d, a (e i).1 • (e i).1
          = ∑ x : s, a x.1 • x.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ m ∈ s, a m • m := Finset.sum_coe_sort s (fun m => a m • m)
  have hval := congrArg (fun m : M => m.1 n) hsum_M
  simpa [b, Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using hval.symm
