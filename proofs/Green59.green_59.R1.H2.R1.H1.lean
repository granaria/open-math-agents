import OMAReductions.R_Green59_green_59_R1_H2_R1

-- Step Green59.green_59.R1.H2.R1.H1: hypothesis H1 of reduction Green59.green_59.R1.H2.R1
-- Credit: @granaria

theorem OMA.solution : OMA.R_Green59_green_59_R1_H2_R1.H1 := by
  intro j N p a hp hpj ha haq q hq
  rw [Nat.primeFactors_mul hp.ne_zero ha.ne', Finset.mem_union] at hq
  rcases hq with hqp | hqa
  · rw [hp.primeFactors, Finset.mem_singleton] at hqp
    subst hqp
    exact hpj
  · exact haq q hqa
