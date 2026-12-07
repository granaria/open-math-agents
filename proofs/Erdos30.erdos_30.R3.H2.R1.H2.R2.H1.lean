import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R2
import Mathlib

namespace OMA.Erdos30R3H2R1H2R2H1

private lemma no_wrap {M : ℕ} {A : Finset ℕ} {F : Finset (ℕ × ℕ)}
    (hbound : ∀ a ∈ A, a < M)
    (hcover : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      b < a → d < c → a - b ≤ c - d → (a - b) + (c - d) = M → (a, b) ∈ F)
    {x₁ x₂ y₁ y₂ : ℕ}
    (hx₁ : x₁ ∈ A \ F.image Prod.fst) (hx₂ : x₂ ∈ A \ F.image Prod.fst)
    (hy₁ : y₁ ∈ A \ F.image Prod.fst) (hy₂ : y₂ ∈ A \ F.image Prod.fst)
    (hwrap : x₁ + x₂ = y₁ + y₂ + M) : False := by
  have hx₁A : x₁ ∈ A := (Finset.mem_sdiff.mp hx₁).1
  have hx₂A : x₂ ∈ A := (Finset.mem_sdiff.mp hx₂).1
  have hy₁A : y₁ ∈ A := (Finset.mem_sdiff.mp hy₁).1
  have hy₂A : y₂ ∈ A := (Finset.mem_sdiff.mp hy₂).1
  have hx₁F : x₁ ∉ F.image Prod.fst := (Finset.mem_sdiff.mp hx₁).2
  have hx₂F : x₂ ∉ F.image Prod.fst := (Finset.mem_sdiff.mp hx₂).2
  have hx₁M : x₁ < M := hbound x₁ hx₁A
  have hx₂M : x₂ < M := hbound x₂ hx₂A
  by_cases hle : x₁ - y₁ ≤ x₂ - y₂
  · have hmem : (x₁, y₁) ∈ F :=
      hcover x₁ hx₁A y₁ hy₁A x₂ hx₂A y₂ hy₂A (by omega) (by omega) hle (by omega)
    exact hx₁F (Finset.mem_image.mpr ⟨(x₁, y₁), hmem, rfl⟩)
  · have hmem : (x₂, y₂) ∈ F :=
      hcover x₂ hx₂A y₂ hy₂A x₁ hx₁A y₁ hy₁A (by omega) (by omega) (by omega) (by omega)
    exact hx₂F (Finset.mem_image.mpr ⟨(x₂, y₂), hmem, rfl⟩)

end OMA.Erdos30R3H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2.H1 := by
  intro M A F hbound hSidon hcover
  let B : Finset ℕ := A \ F.image Prod.fst
  let S : Finset (ZMod M) := B.image (Nat.cast : ℕ → ZMod M)
  refine ⟨S, ?_, ?_⟩
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    rcases Finset.mem_image.mp hi₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hj₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨y₂, hy₂, rfl⟩
    have hx₁A : x₁ ∈ A := (Finset.mem_sdiff.mp hx₁).1
    have hx₂A : x₂ ∈ A := (Finset.mem_sdiff.mp hx₂).1
    have hy₁A : y₁ ∈ A := (Finset.mem_sdiff.mp hy₁).1
    have hy₂A : y₂ ∈ A := (Finset.mem_sdiff.mp hy₂).1
    have hx₁M : x₁ < M := hbound x₁ hx₁A
    have hx₂M : x₂ < M := hbound x₂ hx₂A
    have hy₁M : y₁ < M := hbound y₁ hy₁A
    have hy₂M : y₂ < M := hbound y₂ hy₂A
    have hcast : ((x₁ + x₂ : ℕ) : ZMod M) = ((y₁ + y₂ : ℕ) : ZMod M) := by
      simpa [Nat.cast_add] using hsum
    have hmod : (x₁ + x₂) % M = (y₁ + y₂) % M :=
      (ZMod.natCast_eq_natCast_iff' (x₁ + x₂) (y₁ + y₂) M).mp hcast
    have hcases : x₁ + x₂ = y₁ + y₂ ∨ x₁ + x₂ = y₁ + y₂ + M ∨ y₁ + y₂ = x₁ + x₂ + M := by
      by_cases hxM : x₁ + x₂ < M <;> by_cases hyM : y₁ + y₂ < M
      · rw [Nat.mod_eq_of_lt hxM, Nat.mod_eq_of_lt hyM] at hmod
        omega
      · rw [Nat.mod_eq_of_lt hxM, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hyM] at hmod
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    rcases hcases with heq | hwrap1 | hwrap2
    · rcases hSidon x₁ hx₁A y₁ hy₁A x₂ hx₂A y₂ hy₂A heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (OMA.Erdos30R3H2R1H2R2H1.no_wrap hbound hcover hx₁ hx₂ hy₁ hy₂ hwrap1)
    · exact False.elim (OMA.Erdos30R3H2R1H2R2H1.no_wrap hbound hcover hy₁ hy₂ hx₁ hx₂ hwrap2)
  · have hinj : Set.InjOn (Nat.cast : ℕ → ZMod M) (B : Set ℕ) := by
      intro x hx y hy hxy
      have hxM : x < M := hbound x (Finset.mem_sdiff.mp hx).1
      have hyM : y < M := hbound y (Finset.mem_sdiff.mp hy).1
      have hmod : x % M = y % M := (ZMod.natCast_eq_natCast_iff' x y M).mp hxy
      rwa [Nat.mod_eq_of_lt hxM, Nat.mod_eq_of_lt hyM] at hmod
    have hScard : S.card = B.card := Finset.card_image_of_injOn hinj
    have hsub : A ⊆ B ∪ F.image Prod.fst := by
      intro a ha
      by_cases h : a ∈ F.image Prod.fst
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
    have hcard1 : A.card ≤ B.card + (F.image Prod.fst).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard2 : (F.image Prod.fst).card ≤ F.card := Finset.card_image_le
    omega
