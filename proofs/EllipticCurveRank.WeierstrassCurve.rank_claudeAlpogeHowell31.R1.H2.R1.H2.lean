import OMAReductions.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1
import Mathlib

/-
Step EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1.H2.R1.H2:
Finite generation of the Mordell-Weil group of `claudeAlpogeHowell31` and explicit
2-descent comparison bound `[E(Q) : 2 E(Q)] <= 2^12 * |Cl(O_K)[2]|`.

Parts M0-M6 (Mordell-Weil theorem, weak Mordell-Weil 2-descent map `mu`, and Selmer/class-group
infrastructure) are adapted from
`proofs/EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1.H1.lean`
(Credit: @nijv, shorter version @palvimaki), adapted from
github.com/MichaelStollBayreuth/EllipticCurves (commit 2164fb57f067b75cd515029cddb2be50fd059983),
(c) 2026 Michael Stoll, Apache-2.0, plus the naive height and approximate parallelogram law
for elliptic curves from Mathlib (v4.36.0, (c) Michael Stoll and Mathlib contributors, Apache-2.0).

Part 1 proves primality of the six large prime factors of `Delta(claudeAlpogeHowell31)`
(including the 80-digit prime factor) via kernel-checked Pocklington and Jacobian ECPP certificates.
Parts 2-4 perform the local 2-descent analysis at all primes of the minimal integral model
(good primes, additive prime 5 with unique totally ramified prime above it, 9 ramified
multiplicative primes, and 10 unramified multiplicative primes) and combine it with Dirichlet's
unit theorem (`rank O_K^x <= 2` and positive norm on `Im(mu)`).
-/

abbrev IsMulFG (M : Type*) [Group M] : Prop := Group.FG M
abbrev IsAddFG (M : Type*) [AddGroup M] : Prop := AddGroup.FG M

noncomputable def Ideal.ramIdxU {S : Type*} [CommRing S] (P : Ideal S) (R : Type*) [CommRing R]
    [Algebra R S] : ℕ := Ideal.ramificationIdx' (P.under R) P

instance numberFieldUnitsGroupFG (K : Type*) [Field K] [NumberField K] :
    Group.FG (NumberField.RingOfIntegers K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance

namespace WeierstrassCurve.Affine

section MLFormula
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]


lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]


lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq


lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only


lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner


lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h


end MLFormula

namespace Point
section MLPoint
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]


lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]


lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]


lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]


end MLPoint
end Point

section MLQ
variable {F : Type*} [Field F] {W : Affine F}
lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_setOf_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this


end MLQ
end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)


open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}


lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring


lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]


private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩


lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right, sym2x_neg_left] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field


end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Affine

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

section NaiveHeight


noncomputable def Point.mwHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

lemma Point.mwHeight_eq_logHeight (P : W.Point) : P.mwHeight = logHeight P.xRep :=
  (rfl)

lemma Point.mwHeight_eq_logHeight₁ {P : W.Point} :
    P.mwHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [mwHeight, xRep]
  | some .. => simpa [mwHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.mwHeight_eq_logHeight, Q.mwHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]


theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).mwHeight + (P - Q).mwHeight - 2 * (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end NaiveHeight

section Northcott

instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.mwHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.mwHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..

variable [Northcott (logHeight₁ (K := F))]


end Northcott

end WeierstrassCurve.Affine


section M0


section


section Group

variable {G H : Type*} [Group G] [Group H]


def MonoidHom.ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    G →* H :=
  .ofMapMulInv f fun x y ↦ by
    have (x : G) : f x⁻¹ = (f x)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv', ← mul_one (_ * _)]
      nth_rewrite 1 [← hf₁]
      exact hf _ _ _ <| by group
    rw [eq_mul_inv_iff_mul_eq, eq_comm, ← inv_mul_eq_one, ← mul_assoc, ← this]
    exact hf _ _ _ <| by group


lemma Subgroup.finite_comap_of_injective {f : G →* H} (hf : Function.Injective f)
    (S : Subgroup H) [Finite S] : Finite (S.comap f) :=
  .of_injective (fun x ↦ (⟨f x, x.2⟩ : S)) fun _ _ h ↦
    Subtype.ext <| hf <| congrArg Subtype.val h


instance Subgroup.instFinitePi {ι : Type*} [Finite ι] {G : ι → Type*} [(i : ι) → Group (G i)]
    {S : (i : ι) → Subgroup (G i)} [(i : ι) → Finite (S i)] :
    Finite (Subgroup.pi Set.univ S) :=
  .of_injective (fun x i ↦ (⟨x.1 i, x.2 i (Set.mem_univ i)⟩ : S i)) fun _ _ h ↦
    Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

end Group

section Units

variable {α : Type*} [Monoid α]

lemma IsUnit.exists_pow_eq_unit_iff {a : α} (h : IsUnit a) (n : ℕ) :
    (∃ x, x ^ n = h.unit) ↔ ∃ x, x ^ n = a := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · simpa using congrArg Units.val hx
  · cases n with
    | zero => exact ⟨1, Units.ext (by simpa using hx)⟩
    | succ _ => exact ⟨(isUnit_pow_succ_iff.mp (hx ▸ h)).unit, Units.ext hx⟩


end Units

section modPow


abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range


def QuotientGroup.congrRangePowMonoidHom {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e <| by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e u, by simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm u ^ n, ⟨_, rfl⟩, by simp⟩

namespace Units.modPow

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}

open QuotientGroup

lemma unit_eq_one_iff (ha : IsUnit a) (n : ℕ) :
    (ha.unit : Units.modPow α n) = 1 ↔ ∃ z, z ^ n = a := by
  simp [IsUnit.exists_pow_eq_unit_iff]

lemma unit_mul_unit_mul_unit_eq_one_iff (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (n : ℕ) :
    (ha.unit : Units.modPow α n) * hb.unit * hc.unit = 1 ↔ ∃ z, z ^ n = a * b * c := by
  simp only [← mk_mul, ← IsUnit.unit_mul]
  exact unit_eq_one_iff ((ha.mul hb).mul hc) n

lemma mk_eq_one_iff {u : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = 1 ↔ ∃ w : αˣ, w ^ n = u := by
  simp

lemma mk_eq_mk_iff {u v : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = QuotientGroup.mk v ↔ ∃ w : αˣ, v = u * w ^ n := by
  simp only [QuotientGroup.eq, MonoidHom.mem_range, powMonoidHom_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩, fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩⟩


@[simp]
lemma pow_eq_one {n : ℕ} (m : Units.modPow α n) : m ^ n = 1 := by
  obtain ⟨u, rfl⟩ := mk'_surjective _ m
  rw [mk'_apply, ← mk_pow]
  exact (mk_eq_one_iff n).mpr ⟨u, rfl⟩


def congr (e : α ≃* β) (n : ℕ) : Units.modPow α n ≃* Units.modPow β n :=
  congrRangePowMonoidHom (Units.mapEquiv e) n


noncomputable def piEquiv {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : ℕ) :
    Units.modPow ((i : ι) → α i) n ≃* ((i : ι) → Units.modPow (α i) n) :=
  (congrRangePowMonoidHom MulEquiv.piUnits n).trans <|
    mulEquivPiModRangePowMonoidHom (fun i ↦ (α i)ˣ) n


end Units.modPow

end modPow

section Ideal


end Ideal

section LinearAlgebra


end LinearAlgebra

section Valuation

open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b : L}


lemma Valuation.eq_one_of_mul_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a * b) = 1) :
    v a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = v a * v b := by rw [← map_mul, hab]
    _ ≤ v a * 1 := by gcongr
    _ = v a := mul_one _


lemma Valuation.map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (ht : 1 < v t) :
    v (p.eval t) = v t ^ p.natDegree := by
  set n := p.natDegree with hn
  have h0 : v t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : v (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < v (t ^ n) := by
    rw [map_pow]
    refine v.map_sum_lt (pow_ne_zero n h0) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc v (p.coeff i * t ^ i) ≤ 1 * v t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = v t ^ i := one_mul _
      _ < v t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, v.map_add_eq_of_lt_right hlt, map_pow]


lemma Valuation.le_one_of_root_monic {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (hdeg : p.natDegree ≠ 0)
    (heq : p.eval t = 0) :
    v t ≤ 1 := by
  by_contra! hlt
  have h := v.map_eval_eq_of_one_lt hp hcoeff hlt
  rw [heq, map_zero] at h
  exact (zero_lt_one.trans hlt).ne' (pow_eq_zero_iff hdeg |>.mp h.symm)

end Valuation

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h


lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)


lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]


lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]


lemma IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero (v : HeightOneSpectrum R)
    {n : ℕ} {u z : Kˣ} (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [valuationOfNeZero_eq_iff]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]


variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]


def IsDedekindDomain.HeightOneSpectrum.primesAbove (S : Set (HeightOneSpectrum R)) :
    Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}


instance IsDedekindDomain.HeightOneSpectrum.instLiesOverUnder [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.under R).asIdeal :=
  Ideal.over_under ..

lemma IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff [Algebra.IsIntegral R B]
    (S : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ w.under R ∈ S := by
  refine ⟨fun ⟨v, hv, hva⟩ ↦ ?_, fun hw ↦ ⟨w.under R, hw, rfl⟩⟩
  rwa [show w.under R = v from HeightOneSpectrum.ext hva.symm]


lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_finite [Algebra.IsIntegral R B]
    [Module.IsTorsionFree R B] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  have hsub : primesAbove R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ ↦ Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  refine (hS.biUnion fun v _ ↦ ?_).subset hsub
  have := v.isMaximal
  exact (IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)


def IsDedekindDomain.selmerGroupAbove (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (S : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup (Units.modPow L n) :=
  selmerGroup (R := B) (K := L) (S := HeightOneSpectrum.primesAbove R B S) (n := n)


namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]


variable {A}


end IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]


variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]


end IsDedekindDomain.HeightOneSpectrum

end DedekindDomain

namespace Polynomial

variable {R : Type*} [CommRing R] {g : R[X]}


lemma Monic.resultant_congr_right (hg : g.Monic) {p : R[X]} {n₁ n₂ : ℕ}
    (h₁ : p.natDegree ≤ n₁) (h₂ : n₁ ≤ n₂) :
    g.resultant p g.natDegree n₂ = g.resultant p g.natDegree n₁ := by
  rw [← Nat.add_sub_cancel' h₂, resultant_add_right_deg _ _ _ _ _ h₁, hg.coeff_natDegree,
    one_pow, one_mul]


lemma Monic.resultant_deriv {f : R[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rw [Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg), hf.leadingCoeff, mul_one]

private lemma resultant_X_sub_C_add_mul_derivative (hdeg : 0 < g.natDegree) (x : R) :
    (X - C x).resultant (g + (X - C x) * derivative g) 1 g.natDegree = g.eval x := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [resultant_add_mul_right _ _ _ _ _ hd' (natDegree_X_sub_C_le x),
    resultant_X_sub_C_left _ _ _ le_rfl]

private lemma resultant_add_mul_derivative [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    g.resultant (g + (X - C x) * derivative g) g.natDegree g.natDegree =
      (-1) ^ g.natDegree * g.eval x *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [show g + (X - C x) * derivative g = (X - C x) * derivative g + g * 1 by ring,
    resultant_add_mul_right _ _ _ _ _ (by simp) le_rfl,
    hg.resultant_congr_right natDegree_mul_le (by rw [natDegree_X_sub_C]; lia),
    resultant_mul_right g (X - C x) (derivative g) g.natDegree le_rfl, natDegree_X_sub_C,
    resultant_X_sub_C_right _ _ _ le_rfl,
    ← hg.resultant_congr_right (n₂ := g.natDegree - 1) le_rfl (natDegree_derivative_le g)]


private lemma resultant_derivative_X_sub_C_mul [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).resultant (derivative ((X - C x) * g)) (g.natDegree + 1) g.natDegree =
      (-1) ^ g.natDegree * g.eval x ^ 2 *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hder : derivative ((X - C x) * g) = g + (X - C x) * derivative g := by
    simp [derivative_mul]
  have hDle : (g + (X - C x) * derivative g).natDegree ≤ g.natDegree := by
    have h := natDegree_derivative_le ((X - C x) * g)
    rw [hder, (monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C] at h
    lia
  have h := resultant_mul_left (X - C x) g (g + (X - C x) * derivative g) g.natDegree hDle
  rw [natDegree_X_sub_C, add_comm 1 g.natDegree, resultant_X_sub_C_add_mul_derivative hdeg x,
    resultant_add_mul_derivative hg hdeg x] at h
  rw [hder, h]; ring


theorem discr_X_sub_C_mul (hg : g.Monic) (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).discr = g.discr * g.eval x ^ 2 := by
  nontriviality R
  have hN : ((X - C x) * g).natDegree = g.natDegree + 1 := by
    rw [(monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C, add_comm]
  have h := ((monic_X_sub_C x).mul hg).resultant_deriv (by rw [hN]; lia)
  rw [hN, Nat.triangle_succ, pow_add, Nat.add_sub_cancel,
    resultant_derivative_X_sub_C_mul hg hdeg x, hg.resultant_deriv hdeg] at h
  refine (isUnit_neg_one.pow (g.natDegree * (g.natDegree - 1) / 2 + g.natDegree)).mul_left_cancel ?_
  linear_combination -h


section

variable [Nontrivial R] {q : R[X]} {n : ℕ}

lemma exists_eq_C_mul_X_sub_C_of_natDegree_le_one {p : R[X]} (hdeg : p.natDegree ≤ 1)
    {x : R} (hx : p.IsRoot x) :
    ∃ γ, p = C γ * (X - C x) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  have h1 : (X - C x).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rwa [(monic_X_sub_C x).leadingCoeff, one_mul, leadingCoeff_ne_zero]
  rw [natDegree_mul' h1, natDegree_X_sub_C] at hdeg
  refine ⟨q.coeff 0, ?_⟩
  nth_rw 1 [eq_C_of_natDegree_eq_zero (by lia : q.natDegree = 0), mul_comm]


lemma eq_zero_of_monic_dvd_of_degree_lt (hg : g.Monic) (hdvd : g ∣ q)
    (hq : q.degree < g.degree) : q = 0 :=
  ((modByMonic_eq_self_iff hg).mpr hq).symm.trans <| (modByMonic_eq_zero_iff_dvd hg).mpr hdvd


end

section Sylvester

open Module LinearMap LinearEquiv

variable [Nontrivial R] {p : R[X]} {n : ℕ}


end Sylvester


end Polynomial

open Polynomial LinearMap LinearEquiv

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}

@[simp]
lemma mk_modByMonic (hg : g.Monic) (q : R[X]) : mk g (q %ₘ g) = mk g q := by
  simpa using mk_leftInverse hg (mk g q)

lemma exists_degree_lt_mk_eq [Nontrivial R] (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨q %ₘ g, degree_modByMonic_lt q hg, (mk_modByMonic hg q).symm⟩

lemma mk_eq_mk_iff_of_degree_lt [Nontrivial R] (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) :
    mk g p = mk g q ↔ p = q :=
  ⟨fun h ↦ sub_eq_zero.mp <| eq_zero_of_monic_dvd_of_degree_lt hg (mk_eq_mk.mp h) <|
    (degree_sub_le p q).trans_lt (max_lt hp hq), fun h ↦ h ▸ rfl⟩


section Map

variable {S : Type*} [CommRing S] (σ : R →+* S)


end Map

end AdjoinRoot


section EtaleDecomposition


open Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}


abbrev Factors (f : K[X]) : Type _ := {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ f}

namespace Factors

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.2.1

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.2.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.2.2.2


lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd


lemma mem_normalizedFactors_iff [DecidableEq K] (hf : f ≠ 0) {p : K[X]} :
    p ∈ normalizedFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂ ▸ monic_normalize h₁.ne_zero, h₁, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁.normalize_eq_self, h₃⟩⟩

lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (mem_normalizedFactors_iff hf).mpr hp).injective


lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mp <| Ideal.isCoprime_iff_sup_eq.mpr <|
    Ideal.IsMaximal.coprime_of_ne
      (PrincipalIdealRing.isMaximal_of_irreducible p.irreducible)
      (PrincipalIdealRing.isMaximal_of_irreducible q.irreducible)
      fun h ↦ hne <| Subtype.ext <| eq_of_monic_of_associated p.monic q.monic <|
        Ideal.span_singleton_eq_span_singleton.mp h

lemma isCoprime_span {p q : f.Factors} (hne : p ≠ q) :
    IsCoprime (Ideal.span {(p : K[X])}) (Ideal.span {(q : K[X])}) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime hne)

lemma associated_prod [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical
  
  have hprod : ∏ p : f.Factors, (p : K[X]) =
      ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun p ↦ by
        rw [Multiset.mem_toFinset, mem_normalizedFactors_iff hf]) _ _
      fun x ↦ by rw [Equiv.subtypeEquivRight_apply]
  have hcoe : ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) =
      ∏ p ∈ (normalizedFactors f).toFinset, p :=
    Finset.prod_coe_sort _ fun x ↦ x
  rw [hprod, hcoe, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf).mp hsq),
    Multiset.map_id']
  exact prod_normalizedFactors hf


lemma span_eq_iInf_span (hf : f ≠ 0) (hsq : Squarefree f) :
    Ideal.span {f} = ⨅ p : f.Factors, Ideal.span {(p : K[X])} := by
  have : Fintype f.Factors := @Fintype.ofFinite _ (finite hf)
  rw [Ideal.iInf_span_singleton fun _ _ hpq ↦ isCoprime hpq]
  exact (Ideal.span_singleton_eq_span_singleton.mpr (associated_prod hf hsq)).symm


end Factors

end Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {f : K[X]}

instance instFactIrreducible (p : f.Factors) : Fact (Irreducible (p : K[X])) := ⟨p.irreducible⟩

instance instFiniteDimensional (p : f.Factors) : FiniteDimensional K (AdjoinRoot (p : K[X])) :=
  (powerBasis p.irreducible.ne_zero).finite

instance instNumberField [NumberField K] (p : f.Factors) :
    NumberField (AdjoinRoot (p : K[X])) :=
  .of_module_finite K _


lemma minpoly_root_factor (p : f.Factors) : minpoly K (root (p : K[X])) = (p : K[X]) := by
  rw [minpoly_root p.irreducible.ne_zero, p.monic.leadingCoeff, inv_one, map_one, mul_one]


open IntermediateField in

lemma isSeparable_of_separable (hf : f.Separable) (p : f.Factors) :
    Algebra.IsSeparable K (AdjoinRoot (p : K[X])) := by
  have hsep : IsSeparable K (root (p : K[X])) := by
    rw [IsSeparable, minpoly_root_factor p]
    exact p.separable hf
  have htop : K⟮root (p : K[X])⟯ = ⊤ :=
    adjoin_eq_top_of_algebra (F := K) (S := {root (p : K[X])}) adjoinRoot_eq_top
  have h := (isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot (p : K[X]))).2 hsep
  rw [htop] at h
  exact (isSeparable_top (F := K) (E := AdjoinRoot (p : K[X]))).mp h


noncomputable def equivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
  have : Finite f.Factors := Factors.finite hf
  AlgEquiv.ofRingEquiv (f :=
    (Ideal.quotEquivOfEq (Factors.span_eq_iInf_span hf hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq ↦ Factors.isCoprime_span hpq)
    fun _ ↦ rfl


noncomputable def projFactor (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) :
    AdjoinRoot f →+* AdjoinRoot (p : K[X]) :=
  (Pi.evalRingHom _ p).comp (equivPiFactors hf hsq).toRingEquiv.toRingHom

@[simp]
lemma projFactor_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    projFactor hf hsq p (mk f q) = mk (p : K[X]) q :=
  rfl


noncomputable def modPowEquivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) :
    Units.modPow (AdjoinRoot f) n ≃*
      ((p : f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) n) :=
  (Units.modPow.congr (equivPiFactors hf hsq).toMulEquiv n).trans <|
    Units.modPow.piEquiv (fun p : f.Factors ↦ AdjoinRoot (p : K[X])) n


@[simp]
lemma modPowEquivPiFactors_unit (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) {a : AdjoinRoot f}
    (ha : IsUnit a) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (ha.unit : Units.modPow (AdjoinRoot f) n) p =
      ((ha.map (projFactor hf hsq p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) n) := by
  simp only [modPowEquivPiFactors, MulEquiv.trans_apply, Units.modPow.congr,
    QuotientGroup.congrRangePowMonoidHom, QuotientGroup.congr_mk, Units.modPow.piEquiv,
    QuotientGroup.mulEquivPiModRangePowMonoidHom_apply]
  exact congrArg _ (Units.ext rfl)


end AdjoinRoot

end EtaleDecomposition


section NumberField

open NumberField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

instance Rat.instIsPrincipalIdealRingRingOfIntegers : IsPrincipalIdealRing (𝓞 ℚ) :=
  .of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) Rat.ringOfIntegersEquiv.symm.surjective


theorem isIntegralClosure_int_integralClosure :
    IsIntegralClosure (integralClosure (𝓞 K) L) ℤ L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · exact ⟨⟨x, IsIntegral.tower_top (A := 𝓞 K) hx⟩, rfl⟩
  · have hyint : IsIntegral (𝓞 K) (y : L) := y.2
    have := isIntegral_trans (R := ℤ) (y : L) hyint
    rwa [show (y : L) = x from hy] at this

variable [NumberField K] [FiniteDimensional K L]


theorem NumberField.finite_classGroup_integralClosure :
    Finite (ClassGroup (integralClosure (𝓞 K) L)) := by
  have : NumberField L := .of_module_finite K L
  have := isIntegralClosure_int_integralClosure K L
  have := ClassGroup.fintypeOfAdmissibleOfFinite ℚ L
    (S := integralClosure (𝓞 K) L) AbsoluteValue.absIsAdmissible
  exact Finite.of_fintype _


theorem NumberField.fg_units_integralClosure :
    IsMulFG (integralClosure (𝓞 K) L)ˣ := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] (𝓞 L) :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  exact Group.fg_of_surjective (f := (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).toMonoidHom) (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).surjective


end NumberField


section Discriminant

open NumberField Module

variable {K : Type*} [Field K] [NumberField K]


end Discriminant

end
end M0
section M1


section


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal


section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]


lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩


lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩


end PrincipalIdeal

variable [IsDedekindDomain R]


noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl


noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl


noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]


lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]


theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring


theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]


section NthRoot

variable (R K)


def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

variable {R K} in
lemma mem_nDivisible {n : ℕ} {I : (FractionalIdeal R⁰ K)ˣ} :
    I ∈ nDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K) :=
  Iff.rfl


noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]


noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl


lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]


end NthRoot


section NthRootClass


variable (R K)


def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

variable {R K} in
lemma mem_unitsNDivisible {n : ℕ} {u : Kˣ} :
    u ∈ unitsNDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (spanSingleton R⁰ (u : K)) := by
  rw [unitsNDivisible, Subgroup.mem_comap, mem_nDivisible]
  simp only [coe_toPrincipalIdeal]


def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  (toPrincipalIdeal R K).restrict fun _ hx ↦ hx

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl


noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl


lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩
    
    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩
    
    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end
end M1
section M2


section


open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]


abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

section IdealExtension

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [IsDedekindDomain R]


theorem Ideal.map_eq_top_of_inv_subset {A : Subalgebra R K} {I : Ideal R} (hI : I ≠ ⊥)
    (h : (((I : FractionalIdeal R⁰ K)⁻¹ : FractionalIdeal R⁰ K) : Set K) ⊆ A) :
    Ideal.map (algebraMap R A) I = ⊤ := by
  set M := Ideal.map (algebraMap R A) I
  have key : (1 : Submodule R K) ≤ (M.restrictScalars R).map A.val.toLinearMap := by
    rw [← FractionalIdeal.coe_one, ← mul_inv_cancel₀ (show ((I : FractionalIdeal R⁰ K)) ≠ 0 by simpa using hI),
      FractionalIdeal.coe_mul]
    refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    exact ⟨algebraMap R A a * ⟨y, h hy⟩, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha), rfl⟩
  exact (Ideal.eq_top_iff_one M).mpr (by simpa using Submodule.one_le.mp key)

end IdealExtension

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))


lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv


example : IsFractionRing (S.integer K) K := inferInstance


instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩
  
  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property


lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)


lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2


lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ :=
  Ideal.map_eq_top_of_inv_subset v.ne_bot fun _ hy ↦ mem_integer_of_mem_inv K S hv hy


lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩


lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this


lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))


theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K)
  set J := Ideal.map f (I.comap f)
  
  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J := by
    obtain ⟨s, hs⟩ := (mem_denomIdeal_iff K).mp hd
    have hfx : f d * x = f s := Subtype.ext (by simpa [f] using hs)
    exact hfx ▸ Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)
  
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ J.colon {x} :=
    Ideal.map_le_iff_le_comap.mpr fun d hd ↦ Submodule.mem_colon_singleton.mpr (key d hd)
  simpa using hsub ((Ideal.eq_top_iff_one _).mp (map_denomIdeal_eq_top K S x.property))


instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))


lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])


instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf
  
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne
  
  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)
  
  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]


instance isDedekindDomain : IsDedekindDomain (S.integer K) where


lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set i : S.integer K →+* (v.valuation K).valuationSubring :=
    Subring.inclusion (toSubring_le_valuationSubring K S hv)
  refine ne_top_of_le_ne_top (Ideal.comap_ne_top i (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
    (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
  exact (v.valuation K).mem_maximalIdeal_iff.mpr ((v.valuation_lt_one_iff_mem a).mpr ha)

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM


lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]


noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl


noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1


noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal


lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]


lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))


lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]


instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)


lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))


instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)


instance subsingleton_classGroup [Subsingleton (ClassGroup R)] :
    Subsingleton (ClassGroup (S.integer K)) :=
  (extendedHom_surjective K S).subsingleton


end IsDedekindDomain.SInteger

end
end M2
section M3


section


open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors


theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : IsMulFG G :=
  (GroupFG.iff_add_fg).mpr (Module.Finite.iff_addGroup_fg.mp h)


theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [IsMulFG G] (H : Subgroup G) :
    IsMulFG H :=
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)


theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : IsMulFG φ.ker) (hrange : IsMulFG φ.range) : IsMulFG G := by
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hker)
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hrange)
  
  obtain ⟨V, -, hVfin, hTV⟩ := (Set.exists_subset_image_finite_and (s := Set.univ)).mp
    ⟨T, fun t ht ↦ by simpa using hT.le (Subgroup.subset_closure ht), hTfin, subset_rfl⟩
  refine Group.fg_iff.mpr ⟨V ∪ S, ?_, hVfin.union hSfin⟩
  refine Subgroup.map_injective_of_ker_le φ
    (hS.ge.trans (Subgroup.closure_mono Set.subset_union_right)) le_top
    (le_antisymm (Subgroup.map_mono le_top) ?_)
  rw [← MonoidHom.range_eq_map, ← hT, MonoidHom.map_closure, Set.image_union]
  exact Subgroup.closure_mono (hTV.trans Set.subset_union_left)


namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]


variable (S : Set (HeightOneSpectrum R))


noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl


theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in

noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm


theorem fg_sUnit [IsMulFG Rˣ] (hS : S.Finite) : IsMulFG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective


section Rank

open Module


variable [Finite (ClassGroup R)]


end Rank


variable (S : Set (HeightOneSpectrum R)) (n : ℕ)


noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.modPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl


noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩


lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]


lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  rw [mem_unitsNDivisible, ← (SInteger.heightOneSpectrumEquiv K S).forall_congr_right,
    Subtype.forall]
  exact forall₂_congr fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      ← SInteger.valuationOfNeZero_heightOneSpectrumEquiv K S ⟨v, hv⟩,
      toAdd_valuationOfNeZero, Int.dvd_neg]


noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu ↦ (mem_selmerGroup_iff_unitsNDivisible K S n u).mpr hu

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩


lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩


noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl


theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  simp only [MonoidHom.mem_range, Subtype.ext_iff, coe_sUnitToSelmer, coe_selmerGroupFromUnits,
    Units.modPow.mk_eq_mk_iff]
  refine (S.unitEquivUnitsInteger K).symm.toEquiv.exists_congr fun a ↦ exists_congr fun w ↦ ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, coe_unitEquivUnitsInteger_symm,
    eq_comm]


variable (R) in

theorem finite_selmerGroup [Finite (ClassGroup R)] [IsMulFG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker


section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)


variable {A : Type*} [CommRing A]


end Etale


section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)


end NumberField

end IsDedekindDomain

end
end M3
section M4


section


namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)


lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field


lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field


lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h


namespace Point

variable [W.IsElliptic]


def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]


def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl


def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]


def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }


end Point

end WeierstrassCurve.Affine

end
end M4
section M5


section


section CommRing

variable {R : Type*} [CommRing R]


lemma sq_add_add_eq_mul_mul_of_mul_mul_eq_zero {a b c : R} (h : a * b * c = 0) :
    (a * b + a * c + b * c) ^ 2 = (b * c - a) * (a * c - b) * (a * b - c) := by
  linear_combination (a ^ 2 - a * b * c + 2 * a + b ^ 2 + 2 * b + c ^ 2 + 2 * c + 1) * h


lemma sq_add_mul_eq_mul_mul_of_mul_eq_zero {a b c d e : R} (had : a * d = 0)
    (h : b * c = d - e ^ 2 * a) : (d + e * a) ^ 2 = (d - a) * b * c := by
  grobner

end CommRing

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)


open Polynomial


noncomputable abbrev f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

lemma natDegree_f : W.f.natDegree = 3 := by
  simp only [f]
  compute_degree!

lemma monic_f : W.f.Monic := by
  simp only [f]
  monicity!

lemma f_ne_zero : W.f ≠ 0 := W.monic_f.ne_zero

lemma degree_f : W.f.degree = 3 := by
  rw [degree_eq_natDegree W.f_ne_zero, natDegree_f]; rfl


lemma discr_f : W.f.discr = W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆
    - 27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three W.degree_f]
  simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num


lemma Δ_eq_discr_f [W.IsCharNeTwoNF] : W.Δ = 16 * W.f.discr := by
  rw [Δ_of_isCharNeTwoNF W, W.discr_f]; ring

lemma discr_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.discr ≠ 0 := fun h ↦
  W.isUnit_Δ.ne_zero (by rw [W.Δ_eq_discr_f, h, mul_zero])


protected lemma two_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : (2 : K) ≠ 0 := fun h2 ↦
  W.isUnit_Δ.ne_zero <| by rw [Δ_eq_discr_f]; grind [W.discr_f_ne_zero]

lemma derivative_f : derivative W.f = C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄ := by
  simp [f, C_ofNat]
  ring


lemma aeval_f_mul_add_aeval_derivative_f_mul_eq_discr {A : Type*} [CommRing A] [Algebra K A]
    (t : A) :
    aeval t W.f * ((18 * algebraMap K A W.a₄ - 6 * algebraMap K A W.a₂ ^ 2) * t
        + (15 * algebraMap K A W.a₂ * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₂ ^ 3
          - 27 * algebraMap K A W.a₆))
      + aeval t (derivative W.f) * ((2 * algebraMap K A W.a₂ ^ 2 - 6 * algebraMap K A W.a₄) * t ^ 2
        + (2 * algebraMap K A W.a₂ ^ 3 - 7 * algebraMap K A W.a₂ * algebraMap K A W.a₄
          + 9 * algebraMap K A W.a₆) * t
        + (algebraMap K A W.a₂ ^ 2 * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₄ ^ 2
          + 3 * algebraMap K A W.a₂ * algebraMap K A W.a₆)) = algebraMap K A W.f.discr := by
  rw [derivative_f, discr_f]
  simp only [f, map_add, map_mul, map_pow, map_sub, map_ofNat, aeval_C, aeval_X]
  ring

lemma separable_f [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.Separable := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr (X : K[X])
  simp only [aeval_X_left, AlgHom.id_apply, algebraMap_eq] at h
  obtain ⟨d, c, h⟩ : ∃ d c : K[X], W.f * d + derivative W.f * c = C W.f.discr := ⟨_, _, h⟩
  refine ⟨C W.f.discr⁻¹ * d, C W.f.discr⁻¹ * c, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm d, mul_comm c, h, ← C_mul,
    inv_mul_cancel₀ W.discr_f_ne_zero, C_1]

lemma squarefree_f [W.IsElliptic] [W.IsCharNeTwoNF] : Squarefree W.f :=
  (separable_f W).squarefree

lemma eval_f (x : K) : W.f.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simp [f]

lemma map_eval_f {L : Type*} [CommRing L] [Algebra K L] (x : K) :
    algebraMap K L (W.f.eval x) = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
  simp [f]

lemma equation_iff_eval_f_eq_sq [W.IsCharNeTwoNF] (x y : K) :
    W.Equation x y ↔ W.f.eval x = y ^ 2 := by
  rw [equation_iff x y, eq_comm]
  simp [f]

@[simp]
lemma negY_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x y : K) : W.negY x y = -y := by
  rw [negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring


lemma slope_self_of_isCharNeTwoNF [DecidableEq K] [W.IsCharNeTwoNF] {x y : K}
    (hy : y ≠ W.negY x y) :
    W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) := by
  rw [slope_of_Y_ne rfl hy, negY_of_isCharNeTwoNF, a₁_of_isCharNeTwoNF, zero_mul, sub_zero,
    sub_neg_eq_add, ← two_mul]


lemma ne_zero_of_eval_f_ne_zero [W.IsCharNeTwoNF] {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) : y ≠ 0 :=
  fun h0 ↦ hx <| by simp [(equation_iff_eval_f_eq_sq W x y).mp h, h0]


noncomputable abbrev fCofactor (x : K) : K[X] :=
  X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)

lemma natDegree_fCofactor (x : K) : (W.fCofactor x).natDegree = 2 := by
  simp only [fCofactor]
  compute_degree!

lemma monic_fCofactor (x : K) : (W.fCofactor x).Monic := by
  simp only [fCofactor]
  monicity!

lemma eval_fCofactor_self (x : K) :
    (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
  simp [fCofactor]
  ring

lemma fCofactor_mul_eq (x : K) : W.fCofactor x * (X - C x) = W.f - C (W.f.eval x) := by
  simp [fCofactor, f]
  algebra


lemma C_sub_X_mul_eq_C_sub_fCofactor (x : K) :
    (C x - X) * (X + C (2 * x + W.a₂)) = C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) - W.fCofactor x := by
  simp only [fCofactor, C_eq_algebraMap]
  algebra

lemma f_eq_mul_of_eval_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.f = W.fCofactor x * (X - C x) := by
  simp [fCofactor_mul_eq, hx]

lemma discr_fCofactor (x : K) :
    (W.fCofactor x).discr = (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) := by
  have hdeg : (W.fCofactor x).degree = 2 := by
    rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, W.natDegree_fCofactor x]; rfl
  rw [discr_of_degree_eq_two hdeg]
  simp only [fCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num


lemma discr_f_eq_discr_fCofactor_mul_sq {x : K} (hx : W.f.eval x = 0) :
    W.f.discr = (W.fCofactor x).discr * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx, mul_comm]
  rw [discr_X_sub_C_mul (W.monic_fCofactor x) (by rw [W.natDegree_fCofactor]; norm_num) x,
    W.eval_fCofactor_self x]


private lemma f_dvd_of_fCofactor_dvd {x r s : K} (hx : W.f.eval x = 0) (hr : r ≠ 0)
    (hdvd : W.fCofactor x ∣ (C r * X + C s) ^ 2 - (C x - X)) :
    W.f ∣ (X - C (-s / r)) ^ 2 * (X - C x) - -(C (1 / r) * X + C (-x / r)) ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨C (r⁻¹ ^ 2) * q, ?_⟩
  rw [W.f_eq_mul_of_eval_eq_zero hx]
  simp only [div_eq_mul_inv, map_mul, map_neg, one_mul, map_pow]
  grobner


private lemma mk_sq_ne_mk_C_sub_X {g : K[X]} (hg : g.Monic) (hg2 : 2 ≤ g.natDegree) {q : K[X]}
    (hq : 2 * q.natDegree < g.natDegree) (x : K) :
    AdjoinRoot.mk g q ^ 2 ≠ AdjoinRoot.mk g (C x - X) := by
  have hx : (C x - X).natDegree = 1 := by compute_degree!
  rw [← map_pow, Ne, AdjoinRoot.mk_eq_mk_iff_of_degree_lt hg
    (degree_lt_degree (natDegree_pow_le.trans_lt hq)) (degree_lt_degree (by lia))]
  intro h
  have := congrArg natDegree h
  rw [natDegree_pow, hx] at this
  lia

lemma fCofactor_eq_of_f_eq {xP xQ xR : K} (hf : W.f = (X - C xP) * (X - C xQ) * (X - C xR)) :
    W.fCofactor xP = (X - C xQ) * (X - C xR) ∧ W.fCofactor xQ = (X - C xP) * (X - C xR) ∧
      W.fCofactor xR = (X - C xP) * (X - C xQ) := by
  have key {u v w : K} (h : W.f = (X - C u) * ((X - C v) * (X - C w))) :
      W.fCofactor u = (X - C v) * (X - C w) := by
    have h₀ : W.f.eval u = 0 := by rw [h]; simp
    refine mul_left_cancel₀ (X_sub_C_ne_zero u) ?_
    rw [← h, W.f_eq_mul_of_eval_eq_zero h₀, mul_comm]
  exact ⟨key <| by rw [hf]; ring, key <| by rw [hf]; ring, key <| by rw [hf]; ring⟩


lemma deriv_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr x
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply, hx, zero_mul, zero_add,
    derivative_f, eval_add, eval_mul, eval_C, eval_X, eval_pow] at h
  exact left_ne_zero_of_mul (h ▸ W.discr_f_ne_zero)


abbrev A : Type _ := AdjoinRoot W.f


lemma exists_mk_eq (a : W.A) :
    ∃ r s t, a = AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq W.monic_f a
  rw [degree_eq_natDegree W.monic_f.ne_zero, natDegree_f] at hp
  exact ⟨_, _, _, congrArg (AdjoinRoot.mk W.f) <|
    eq_quadratic_of_degree_le_two <| Order.lt_succ_iff.mp hp⟩

lemma exists_X_sub_C_mul_eq (r s t : K) (hr : r ≠ 0) :
    ∃ ξ l m, AdjoinRoot.mk W.f (X - C ξ) * AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) =
       AdjoinRoot.mk W.f (C l * X + C m) := by
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨s / r - W.a₂, t - W.a₄ * r - s ^ 2 / r + W.a₂ * s,
    -W.a₆ * r - t * s / r + W.a₂ * t, ?_⟩
  rw [← map_mul, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
  refine ⟨C r, ?_⟩
  simp only [f, div_eq_mul_inv, map_sub, map_add, map_mul, map_pow, map_neg]
  grobner


abbrev A' (x : K) : Type _ := AdjoinRoot (W.fCofactor x)

lemma exists_mk_eq' {x : K} (a : W.A' x) :
    ∃ r s, a = AdjoinRoot.mk (W.fCofactor x) (C r * X + C s) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq (W.monic_fCofactor x) a
  rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, natDegree_fCofactor] at hp
  exact ⟨_, _, congrArg (AdjoinRoot.mk (W.fCofactor x)) <|
    eq_X_add_C_of_natDegree_le_one <| natDegree_le_of_degree_le <| Order.lt_succ_iff.mp hp⟩


noncomputable def equivProdA' [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    W.A ≃+* K × W.A' x :=
  let eA : W.A ≃+* K[X] ⧸ (Ideal.span {X - C x} * Ideal.span {W.fCofactor x}) :=
    Ideal.quotEquivOfEq <| by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← W.f_eq_mul_of_eval_eq_zero hx]
  have H : IsCoprime (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr <|
      (W.f_eq_mul_of_eval_eq_zero hx ▸ separable_f W).isCoprime.symm
  eA.trans <|
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x})
      H).trans <|
    RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv x |>.toRingEquiv) (RingEquiv.refl _)

lemma equivProdA'_apply [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) (p : K[X]) :
    W.equivProdA' hx (AdjoinRoot.mk W.f p) = (p.eval x, AdjoinRoot.mk (W.fCofactor x) p) :=
  rfl


lemma isUnit_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p : K[X]} :
    IsUnit (AdjoinRoot.mk W.f p) ↔
      IsUnit (p.eval x) ∧ IsUnit (AdjoinRoot.mk (W.fCofactor x) p) := by
  let e := W.equivProdA' hx
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · have : IsUnit (e _) := e.toRingHom.isUnit_map H
    rwa [W.equivProdA'_apply hx, Prod.isUnit_iff] at this
  · have : IsUnit (eval x p, AdjoinRoot.mk (W.fCofactor x) p) := by rwa [Prod.isUnit_iff]
    have : IsUnit (e.symm _) := e.symm.toRingHom.isUnit_map this
    convert this
    rw [RingEquiv.eq_symm_apply, W.equivProdA'_apply hx]

variable {W}

lemma isUnit_mk_sub_X_of_eval_f_ne_zero {x : K} (h : W.f.eval x ≠ 0) :
    IsUnit <| AdjoinRoot.mk W.f (C x - X) := by
  refine .of_mul_eq_one (AdjoinRoot.mk W.f (C (W.f.eval x)⁻¹ * W.fCofactor x)) ?_
  rw [← map_mul, mul_left_comm,
    show (1 : W.A) = AdjoinRoot.mk W.f (1 - C (eval x W.f)⁻¹ * W.f) by simp]
  congr 1
  have h1 : (C x - X) * W.fCofactor x = C (W.f.eval x) - W.f := by
    linear_combination -W.fCofactor_mul_eq x
  rw [h1, mul_sub, ← C_mul, inv_mul_cancel₀ h, map_one]

section

variable [W.IsCharNeTwoNF]

lemma y_eq_zero_of_eval_f_eq_zero {x y : K} (h : W.Equation x y) (hf : W.f.eval x = 0) :
    y = 0 := by
  rwa [equation_iff_eval_f_eq_sq, hf, eq_comm, sq_eq_zero_iff] at h

variable [W.IsElliptic]

lemma isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero {x : K} (h : W.f.eval x = 0) :
    IsUnit <| AdjoinRoot.mk W.f <| C x - X + W.fCofactor x := by
  have H : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := deriv_f_ne_zero W h
  rw [isUnit_mk_iff W h, map_add, AdjoinRoot.mk_self, add_zero]
  refine ⟨?_, .of_mul_eq_one (AdjoinRoot.mk _
    (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂)))) ?_⟩
  · simpa [isUnit_iff_ne_zero, W.eval_fCofactor_self] using H
  · rw [← map_mul, mul_left_comm, W.C_sub_X_mul_eq_C_sub_fCofactor, mul_sub, ← C_mul]
    simp [inv_mul_cancel₀ H]


end


abbrev M : Type _ := Units.modPow W.A 2

lemma M.sq_eq_one (m : W.M) : m ^ 2 = 1 := Units.modPow.pow_eq_one m

lemma M.mul_self (m : W.M) : m * m = 1 := by rw [← sq, sq_eq_one]


variable [DecidableEq K] [W.IsCharNeTwoNF]

section μ₀

variable [W.IsElliptic]


noncomputable def μX (x : K) : W.M :=
  if hx : W.f.eval x = 0
    then (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit
    else (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit

@[simp] lemma μX_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.μX x = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit := by
  simp only [μX, dif_pos hx]

@[simp] lemma μX_of_eval_f_ne_zero {x : K} (hx : W.f.eval x ≠ 0) :
    W.μX x = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit := by
  simp only [μX, dif_neg hx]


noncomputable def μ₀ : W.Point → W.M
  | 0 => 1
  | .some x _ _ => W.μX x

@[simp] lemma μ₀_zero : W.μ₀ 0 = 1 := rfl

@[simp] lemma μ₀_some {x y : K} (h : W.Nonsingular x y) : W.μ₀ (.some x y h) = W.μX x := rfl

end μ₀


lemma Point.exists_eq_f_sub_sq_of_add_add_eq_zero {xP yP xQ yQ xR yR : K}
    (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) :
    ∃ pol, (X - C xP) * (X - C xQ) * (X - C xR) = W.f - pol ^ 2 ∧ pol.natDegree ≤ 1 := by
  refine ⟨linePolynomial xP yP <| W.slope xP xQ yP yQ, ?_, ?_⟩
  · have hgeneric : ¬(xP = xQ ∧ yP = W.negY xQ yQ) := by
      by_contra H
      simp [add_of_Y_eq H.1 H.2] at hPQR
    have := addPolynomial_slope hP.1 hQ.1 hgeneric |>.symm
    rw [neg_eq_iff_eq_neg] at this
    convert this using 1
    · congr
      rw [add_eq_zero_iff_eq_neg, neg_some, add_some hgeneric] at hPQR
      grind
    · simp [addPolynomial, polynomial]
  · simp only [linePolynomial, natDegree_add_C]
    compute_degree

open Point in
private lemma xQ_ne_xP_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h : W.f.eval xP = 0) :
    xQ ≠ xP := by
  contrapose! hPQR
  rw! [hPQR] at hQ ⊢
  rw! [y_eq_zero_of_eval_f_eq_zero hP.1 h, y_eq_zero_of_eval_f_eq_zero hQ.1 h]
  rw [add_self_of_Y_eq <| by simp, zero_add]
  exact some_ne_zero hR

open Point in

private lemma f_eq_prod_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.f = (X - C xP) * (X - C xQ) * (X - C xR) := by
  have hPQ : xQ ≠ xP := xQ_ne_xP_of_eval_f_eq_zero hP hQ hR hPQR h₁
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  have hpol₀ : pol = 0 := by
    refine pol.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {xP, xQ} (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      apply_fun (·.eval x) at hpol
      rcases hx with rfl | rfl <;>
        rw [eval_sub, ‹eval x (f W) = 0›] at hpol <;>
        simpa using hpol
    · grind
  rwa [hpol₀, zero_pow two_ne_zero, sub_zero, eq_comm] at hpol


private lemma exists_pol_of_eq_two_smul {x y : K} (h : W.Nonsingular x y) {P : W.Point}
    (hP : Point.some x y h = 2 • P) :
    ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  match P with
  | 0 => simp at hP 
  | .some ξ η h' =>
    rw [← sub_eq_zero, sub_eq_add_neg, two_smul, neg_add, ← add_assoc, add_rotate,
      Point.neg_some] at hP
    have H : W.Nonsingular ξ (W.negY ξ η) := (nonsingular_neg ξ η).mpr h'
    obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero H H h hP
    rw [← sq] at hpol
    obtain ⟨l, m, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hpol₁
    exact ⟨_, _, _, hpol⟩

variable [W.IsElliptic]

section μ₀_helper_lemmas

open Point

lemma μ₀_mul_eq_one (P : W.Point) : W.μ₀ P * W.μ₀ (-P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => rw [Point.neg_some h, μ₀_some, μ₀_some, M.mul_self]

variable {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ)
  (hR : W.Nonsingular xR yR) (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0)

include hPQR

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  have hf := f_eq_prod_of_eval_f_eq_zero hP hQ hR hPQR h₁ h₂
  have h₃ : W.f.eval xR = 0 := by rw [hf]; simp
  obtain ⟨hfcP, hfcQ, hfcR⟩ := W.fCofactor_eq_of_f_eq hf
  rw [μX_of_eval_f_eq_zero h₁, μX_of_eval_f_eq_zero h₂, μX_of_eval_f_eq_zero h₃,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  simp only [hfcP, hfcQ, hfcR,
    show ∀ (a b c : K), C a - X + (X - C b) * (X - C c) =
      (X - C b) * (X - C c) - (X - C a) by intro a b c; ring]
  rw [map_sub, map_sub _ _ (X - C xQ), map_sub _ _ (X - C xR)]
  simp only [map_mul]
  rw [← sq_add_add_eq_mul_mul_of_mul_mul_eq_zero <| by rw [← map_mul, ← map_mul, ← hf]; simp]
  exact ⟨_, rfl⟩


private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne (h : W.f.eval xP = 0)
    (hQ₀ : W.f.eval xQ ≠ 0) (hR₀ : W.f.eval xR ≠ 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rw [μX_of_eval_f_eq_zero h, μX_of_eval_f_ne_zero hQ₀, μX_of_eval_f_ne_zero hR₀,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  obtain ⟨γ, rfl⟩ : ∃ γ, pol = C γ * (X - C xP) := by
    apply_fun (·.eval xP) at hpol
    rw [eval_sub, h] at hpol
    exact exists_eq_C_mul_X_sub_C_of_natDegree_le_one hpol₁ (by simpa using hpol)
  rw [W.f_eq_mul_of_eval_eq_zero h, mul_assoc, mul_comm (W.fCofactor _),
    show (C γ * (X - C xP)) ^ 2 = (X - C xP) * (C γ ^ 2 * (X - C xP)) by ring, ← mul_sub] at hpol
  replace hpol := mul_left_cancel₀ (X_sub_C_ne_zero xP) hpol
  simp only [← map_mul]
  rw [show (C xP - X + fCofactor W xP) * (C xQ - X) * (C xR - X) =
    (fCofactor W xP - (X - C xP)) * (X - C xQ) * (X - C xR) by ring, map_mul, map_mul, map_sub]
  rw [← sq_add_mul_eq_mul_mul_of_mul_eq_zero (e := AdjoinRoot.mk W.f (C γ)) ?H₁ ?H₂]
  case H₁ =>
    rw [← map_mul, mul_comm, ← f_eq_mul_of_eval_eq_zero W h]
    simp
  case H₂ => simp only [← map_mul, ← map_pow, ← map_sub, hpol]
  exact ⟨_, rfl⟩

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero (h : W.f.eval xP = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  by_cases hQ₀ : W.f.eval xQ = 0
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hQ hR hPQR h hQ₀
  by_cases hR₀ : W.f.eval xR = 0
  · rw [mul_right_comm]
    rw [add_right_comm] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hR hQ hPQR h hR₀
  exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne hP hQ hR hPQR h hQ₀ hR₀

lemma μX_mul_mul_eq_one : W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rcases eq_or_ne (W.f.eval xP) 0 with HP | HP
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero hP hQ hR hPQR HP
  rcases eq_or_ne (W.f.eval xQ) 0 with HQ | HQ
  · rw [mul_comm (W.μX xP)]
    rw [add_comm (Point.some xP ..)] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hQ hP hR hPQR HQ
  rcases eq_or_ne (W.f.eval xR) 0 with HR | HR
  · rw [mul_comm, ← mul_assoc]
    rw [add_comm, ← add_assoc] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hR hP hQ hPQR HR
  rw [μX_of_eval_f_ne_zero HP, μX_of_eval_f_ne_zero HQ, μX_of_eval_f_ne_zero HR,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  simp only [← map_mul, hpol, neg_sub,
    show (C xP - X) * (C xQ - X) * (C xR - X) = -((X - C xP) * (X - C xQ) * (X - C xR))
      by algebra]
  simp

end μ₀_helper_lemmas

lemma μ₀_mul_mul_eq_one_of_add_add_eq_zero {P Q R : W.Point} (hPQR : P + Q + R = 0) :
    μ₀ P * μ₀ Q * μ₀ R = 1 := by
  match P, Q, R with
  | 0, _, _ =>
    rw [zero_add, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, one_mul, hPQR, μ₀_mul_eq_one]
  | .some .., 0, _
  | .some .., .some .., 0 =>
    rw [add_zero, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, mul_one, hPQR, μ₀_mul_eq_one]
  | .some xP yP hP, .some xQ yQ hQ, .some xR yR hR =>
    simp only [μ₀_some]
    exact μX_mul_mul_eq_one hP hQ hR hPQR


noncomputable def μ : Multiplicative W.Point →* W.M :=
  .ofMapMulMulEqOne (f := μ₀ ∘ Multiplicative.toAdd) (by simp) fun P' Q' R' ↦ by
    simp_rw [← toAdd_eq_zero, toAdd_mul, Function.comp_apply]
    exact μ₀_mul_mul_eq_one_of_add_add_eq_zero

@[simp]
lemma μ_apply (P : W.Point) : μ (.ofAdd P) = μ₀ P := rfl

@[simp]
lemma μ₀_two_nsmul (P : W.Point) : W.μ₀ (2 • P) = 1 := by
  rw [← μ_apply, ofAdd_nsmul, map_pow, M.sq_eq_one]


private lemma exists_eq_two_smul_of_identities {x y ξ l m : K} (h : W.Nonsingular x y)
    (H₂ : x + 2 * ξ = l ^ 2 - W.a₂) (H₁ : 2 * x * ξ + ξ ^ 2 = W.a₄ - 2 * l * m)
    (H₀ : x * ξ ^ 2 = -W.a₆ + m ^ 2) :
    ∃ P, Point.some x y h = 2 • P := by
  
  have hy₀ : l * ξ + m ≠ 0 := fun h0 ↦ W.deriv_f_ne_zero (x := ξ)
    (by rw [eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀ + (l * ξ + m) * h0)
    (by linear_combination 2 * ξ * H₂ - H₁ + 2 * l * h0)
  have h2y : 2 * (l * ξ + m) ≠ 0 := mul_ne_zero W.two_ne_zero hy₀
  have hy : l * ξ + m ≠ W.negY ξ (l * ξ + m) :=
    sub_ne_zero.mp <| by rwa [negY_of_isCharNeTwoNF, sub_neg_eq_add, ← two_mul]
  have hsl : W.slope ξ ξ (l * ξ + m) (l * ξ + m) = l := by
    rw [W.slope_self_of_isCharNeTwoNF hy, div_eq_iff h2y]
    linear_combination 2 * ξ * H₂ - H₁
  let P : W.Point := .some ξ (l * ξ + m) <| equation_iff_nonsingular.mp <| by
    rw [equation_iff_eval_f_eq_sq, eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀
  suffices .some x y h = 2 • P ∨ .some x y h = 2 • (-P) from this.casesOn (⟨_, ·⟩) (⟨_, ·⟩)
  simp only [smul_neg, P, two_smul, Point.add_self_of_Y_ne hy, ← Point.X_eq_iff, hsl, addX,
    a₁_of_isCharNeTwoNF, zero_mul, add_zero]
  linear_combination H₂


lemma exists_eq_two_smul_iff {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  refine ⟨fun ⟨P, hP⟩ ↦ exists_pol_of_eq_two_smul h hP, fun ⟨ξ, l, m, H⟩ ↦ ?_⟩
  have H' : X ^ 3 - C (x + 2 * ξ) * X ^ 2 + C (2 * x * ξ + ξ ^ 2) * X - C (x * ξ ^ 2) =
      X ^ 3 - C (l ^ 2 - W.a₂) * X ^ 2 + C (W.a₄ - 2 * l * m) * X - C (-W.a₆ + m ^ 2) := by
    simp only [f] at H
    convert H using 1 <;> { simp only [C_eq_algebraMap]; algebra }
  replace H' n := congrArg (fun p ↦ p.coeff n) H'
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at H'
  exact exists_eq_two_smul_of_identities h (by simpa using congrArg (-·) (H' 2))
    (by simpa using H' 1) (by simpa using congrArg (-·) (H' 0))


lemma exists_eq_two_smul_iff' {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, AdjoinRoot.mk W.f ((X - C ξ) ^ 2 * (X - C x)) =
        AdjoinRoot.mk W.f (-(C l * X + C m) ^ 2) := by
  rw [exists_eq_two_smul_iff]
  refine ⟨fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩, fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩⟩
  · rw [H, map_sub, sub_eq_add_neg, map_neg, add_eq_right]
    simp
  · rw [AdjoinRoot.mk_eq_mk, sub_neg_eq_add] at H
    have hmon : ((X - C ξ) ^ 2 * (X - C x) + (C l * X + C m) ^ 2).Monic := by monicity!
    have hf := eq_of_dvd_of_natDegree_le_of_leadingCoeff H
      (by rw [natDegree_f]; compute_degree!) (by rw [W.monic_f.leadingCoeff, hmon.leadingCoeff])
    linear_combination -hf

section kernel

variable {x y : K} (h : W.Nonsingular x y)

include h

private lemma eq_two_smul_of_μ_eq_one_of_ne (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x ≠ 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_ne_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨r, s, t, rfl⟩ := W.exists_mk_eq z
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz
    exact mk_sq_ne_mk_C_sub_X W.monic_f (by rw [natDegree_f]; norm_num)
      (by have := natDegree_linear_le (a := s) (b := t); rw [natDegree_f]; lia) x hz
  obtain ⟨ξ, l, m, H⟩ := W.exists_X_sub_C_mul_eq r s t hr
  rw [← map_mul] at H
  refine ⟨ξ, l, m, ?_⟩
  apply_fun (fun p ↦ AdjoinRoot.mk W.f (X - C ξ) ^ 2 * p) at hz
  rw [← neg_inj, eq_comm, ← map_pow, ← map_mul, ← map_neg] at hz
  conv_rhs at hz => rw [← map_pow, ← map_mul, ← mul_pow, map_pow, H, ← map_pow, ← map_neg]
  convert hz
  ring

private lemma eq_two_smul_of_μ_eq_one_of_eq (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x = 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r, s, hrs⟩ := W.exists_mk_eq' (AdjoinRoot.mk (W.fCofactor x) p)
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz
  have hdvd : W.fCofactor x ∣ W.f := ⟨X - C x, W.f_eq_mul_of_eval_eq_zero hx⟩
  have hz' : AdjoinRoot.mk (W.fCofactor x) (p ^ 2) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X + W.fCofactor x) :=
    AdjoinRoot.mk_eq_mk.mpr <| hdvd.trans hz
  rw [map_pow, hrs, map_add _ _ (fCofactor ..), AdjoinRoot.mk_self, add_zero] at hz'
  have hr₀ : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz'
    exact mk_sq_ne_mk_C_sub_X (W.monic_fCofactor x) (W.natDegree_fCofactor x).ge
      (by rw [natDegree_fCofactor, natDegree_C]; norm_num) x hz'
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz'
  exact ⟨-s / r, 1 / r, -x / r, AdjoinRoot.mk_eq_mk.mpr (W.f_dvd_of_fCofactor_dvd hx hr₀ hz')⟩

lemma eq_two_smul_of_μ_eq_one (hμ : (μ <| .ofAdd <| .some x y h) = 1) :
    ∃ P : W.Point, .some x y h = 2 • P := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · exact eq_two_smul_of_μ_eq_one_of_eq h hμ hx
  · exact eq_two_smul_of_μ_eq_one_of_ne h hμ hx

end kernel


lemma ker_μ_eq : (μ (W := W)).ker = (nsmulAddMonoidHom 2).range.toSubgroup := by
  ext P'
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [MonoidHom.mem_ker, μ_apply, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
    AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply]
  constructor
  · match P with
    | 0 => exact fun _ ↦ ⟨0, by simp⟩
    | .some x y h => exact fun hμ ↦ (eq_two_smul_of_μ_eq_one h hμ).imp fun Q hQ ↦ hQ.symm
  · rintro ⟨Q, rfl⟩
    exact μ₀_two_nsmul Q


lemma finite_index_range_nsmulAddMonoidHom_two_iff :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex ↔ Finite (μ (W := W)).range := by
  rw [← AddSubgroup.finiteIndex_toSubgroup_iff, ← ker_μ_eq,
    Equiv.finite_iff (QuotientGroup.quotientKerEquivRange (μ (W := W))).symm.toEquiv]
  exact Subgroup.finiteIndex_iff_finite_quotient

end WeierstrassCurve.Affine


section Cubic


open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t s a b c : L}

private lemma Valuation.map_cubic_deriv_le_one (ha : v a ≤ 1) (hb : v b ≤ 1) (ht : v t ≤ 1) :
    v (3 * t ^ 2 + 2 * a * t + b) ≤ 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  (3 * t' ^ 2 + 2 * a' * t' + b').prop

private lemma Valuation.map_cubic_deriv_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {δ : L} (hδ : v δ = 1)
    (hmul : (3 * t ^ 2 + 2 * a * t + b) * ((2 * a ^ 2 - 6 * b) * t ^ 2
      + (2 * a ^ 3 - 7 * a * b + 9 * c) * t + (a ^ 2 * b - 4 * b ^ 2 + 3 * a * c)) = δ) :
    v (3 * t ^ 2 + 2 * a * t + b) = 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  let c' : v.integer := ⟨c, hc⟩
  v.eq_one_of_mul_eq_one (v.map_cubic_deriv_le_one ha hb ht)
    ((2 * a' ^ 2 - 6 * b') * t' ^ 2 + (2 * a' ^ 3 - 7 * a' * b' + 9 * c') * t'
      + (a' ^ 2 * b' - 4 * b' ^ 2 + 3 * a' * c')).prop (hmul ▸ hδ)

private lemma Valuation.map_cofactor_eq_one (ha : v a ≤ 1) (ht : v t ≤ 1) (hs : v s ≤ 1)
    (hlt : v (s - t) < 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1) :
    v (s ^ 2 + t * s + t ^ 2 + a * (s + t) + b) = 1 := by
  have h2t : v (s + 2 * t + a) ≤ 1 :=
    let t' : v.integer := ⟨t, ht⟩
    let a' : v.integer := ⟨a, ha⟩
    let s' : v.integer := ⟨s, hs⟩
    (s' + 2 * t' + a').prop
  have hlt' : v ((s - t) * (s + 2 * t + a)) < v (3 * t ^ 2 + 2 * a * t + b) := by
    rw [hderiv, map_mul]
    exact (mul_le_of_le_one_right' h2t).trans_lt hlt
  rw [show s ^ 2 + t * s + t ^ 2 + a * (s + t) + b
      = (s - t) * (s + 2 * t + a) + (3 * t ^ 2 + 2 * a * t + b) by ring,
    v.map_add_eq_of_lt_right hlt', hderiv]

private lemma Valuation.map_sub_eq_one_or_eq_map_sq (ha : v a ≤ 1) (ht : v t ≤ 1) {x y : L}
    (hx : v x ≤ 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1)
    (hfac : (x - t) * (x ^ 2 + t * x + t ^ 2 + a * (x + t) + b) = y ^ 2) :
    v (x - t) = 1 ∨ v (x - t) = v y ^ 2 := by
  by_cases h1 : v (x - t) = 1
  · exact .inl h1
  refine .inr ?_
  have hlt : v (x - t) < 1 := lt_of_le_of_ne ((v.map_sub x t).trans (max_le hx ht)) h1
  rw [← map_pow, ← hfac, map_mul, v.map_cofactor_eq_one ha ht hx hlt hderiv, mul_one]

variable [Nontrivial L]

private lemma cubic_coeff_le_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) :
    ∀ i < (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree,
      v ((X ^ 3 + C a * X ^ 2 + C b * X + C c).coeff i) ≤ 1 := by
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  intro i hi
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]

private lemma Valuation.map_cubic_of_one_lt (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : 1 < v t) :
    v (t ^ 3 + a * t ^ 2 + b * t + c) = v t ^ 3 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := v.map_eval_eq_of_one_lt hp (cubic_coeff_le_one v ha hb hc) ht
  rw [hdeg] at h
  simpa using h

private lemma Valuation.le_one_of_root_cubic (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    v t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine v.le_one_of_root_monic hp (cubic_coeff_le_one v ha hb hc) (by rw [hdeg]; norm_num) ?_
  simpa using heq

private lemma Valuation.map_sub_add_cofactor_eq_one [NoZeroDivisors L] (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hs : s ^ 3 + a * s ^ 2 + b * s + c = 0) (ht : t ^ 3 + a * t ^ 2 + b * t + c = 0)
    (hderiv : v (3 * s ^ 2 + 2 * a * s + b) = 1) :
    v (s - t + (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b))) = 1 := by
  have hs1 : v s ≤ 1 := v.le_one_of_root_cubic ha hb hc hs
  have ht1 : v t ≤ 1 := v.le_one_of_root_cubic ha hb hc ht
  have hprod : (s - t) * (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b)) = 0 := by
    linear_combination hs - ht
  rcases mul_eq_zero.mp hprod with h0 | h0
  · 
    rw [h0, zero_add,
      show t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b) = 3 * s ^ 2 + 2 * a * s + b by
        linear_combination -(t + 2 * s + a) * h0, hderiv]
  · 
    rw [h0, add_zero]
    have h2t : v (2 * s + t + a) ≤ 1 :=
      let t' : v.integer := ⟨t, ht1⟩
      let a' : v.integer := ⟨a, ha⟩
      let s' : v.integer := ⟨s, hs1⟩
      (2 * s' + t' + a').prop
    refine v.eq_one_of_mul_eq_one ((v.map_sub s t).trans (max_le hs1 ht1)) h2t ?_
    rw [show (s - t) * (2 * s + t + a) = 3 * s ^ 2 + 2 * a * s + b by linear_combination -h0,
      hderiv]

end Cubic

section CubicField

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b c : L}

private lemma Valuation.map_sub_eq_map_div_sq (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {x y : L} (hx : 1 < v x) (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) :
    v (x - t) = v (y / x) ^ 2 := by
  have hx0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hval : v y ^ 2 = v x ^ 3 := by rw [← map_pow, heq, v.map_cubic_of_one_lt ha hb hc hx]
  rw [v.map_sub_eq_of_lt_left (ht.trans_lt hx), map_div₀, div_pow, hval, pow_succ,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0)]

end CubicField

namespace WeierstrassCurve

variable {K Γ : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ]


structure IsIntegralAt (W : WeierstrassCurve K) (v : Valuation K Γ) : Prop where
  a₁ : v W.a₁ ≤ 1
  a₂ : v W.a₂ ≤ 1
  a₃ : v W.a₃ ≤ 1
  a₄ : v W.a₄ ≤ 1
  a₆ : v W.a₆ ≤ 1


lemma isIntegralAt_of_isCharNeTwoNF {W : WeierstrassCurve K} [W.IsCharNeTwoNF] {v : Valuation K Γ}
    (ha₂ : v W.a₂ ≤ 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1) : W.IsIntegralAt v :=
  ⟨by simp [a₁_of_isCharNeTwoNF], ha₂, by simp [a₃_of_isCharNeTwoNF], ha₄, ha₆⟩


end WeierstrassCurve

namespace WeierstrassCurve.Affine

open IsDedekindDomain Polynomial UniqueFactorizationMonoid


variable {K : Type*} [Field K] (W : Affine K)


def badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] :
    Set (HeightOneSpectrum R) :=
  {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K W.Δ ≠ 1} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆


lemma finite_badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes R).Finite :=
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one W.two_ne_zero).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one W.isUnit_Δ.ne_zero)).union
      (HeightOneSpectrum.Support.finite R W.a₂)).union
        (HeightOneSpectrum.Support.finite R W.a₄)).union
          (HeightOneSpectrum.Support.finite R W.a₆)

section BadPrimes

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}

lemma valuation_a₂_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma isIntegralAt_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    W.IsIntegralAt (v.valuation K) :=
  isIntegralAt_of_isCharNeTwoNF (W.valuation_a₂_le_one_of_notMem_badPrimes R hv)
    (W.valuation_a₄_le_one_of_notMem_badPrimes R hv)
    (W.valuation_a₆_le_one_of_notMem_badPrimes R hv)

lemma valuation_Δ_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.Δ = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inr hne))))

lemma valuation_two_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inl hne))))


lemma valuation_discr_eq_one_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    v.valuation K W.f.discr = 1 := by
  have h16 : v.valuation K 16 = 1 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num, map_pow,
      W.valuation_two_eq_one_of_notMem_badPrimes R hv, one_pow]
  have hΔ := W.valuation_Δ_eq_one_of_notMem_badPrimes R hv
  rwa [W.Δ_eq_discr_f, map_mul, h16, one_mul] at hΔ

end BadPrimes

section DerivativeUnit


open WithZero in
private lemma eq_one_of_le_one_of_exp_neg_one_le_sq {t : ℤᵐ⁰} (h1 : t ≤ 1)
    (h2 : exp (-1) ≤ t ^ 2) : t = 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at h2
  rw [← exp_log ht0] at h1 h2 ⊢
  rw [← exp_nsmul, two_nsmul] at h2
  rw [← exp_zero] at h1
  rw [exp_eq_one]
  have e1 := exp_le_exp.mp h1
  have e2 := exp_le_exp.mp h2
  omega

open WithZero in

lemma valuation_deriv_eval_eq_one {v : Valuation K ℤᵐ⁰} {x : K} (hx : W.f.eval x = 0)
    (hW : W.IsIntegralAt v) (hd : exp (-1) ≤ v W.f.discr) :
    v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1 := by
  have hx1 : v x ≤ 1 := by
    rw [eval_f] at hx
    exact v.le_one_of_root_cubic hW.a₂ hW.a₄ hW.a₆ hx
  have hfx : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∈ v.integer :=
    add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx1 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) hW.a₂) hx1)) hW.a₄
  have hcd' : (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) ∈ v.integer :=
    sub_mem (pow_mem (add_mem hx1 hW.a₂) 2) (mul_mem (ofNat_mem _ 4)
      (add_mem (add_mem (pow_mem hx1 2) (mul_mem hW.a₂ hx1)) hW.a₄))
  have hcd : v (W.fCofactor x).discr ≤ 1 := by rw [W.discr_fCofactor x]; exact hcd'
  rw [W.discr_f_eq_discr_fCofactor_mul_sq hx, map_mul, map_pow] at hd
  exact eq_one_of_le_one_of_exp_neg_one_le_sq hfx (hd.trans (mul_le_of_le_one_left' hcd))

end DerivativeUnit

section RingOfIntegers

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]


noncomputable abbrev ringOfIntegersFactor (p : W.f.Factors) : Type _ :=
  integralClosure R (AdjoinRoot (p : K[X]))


instance isDedekindDomain_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsDedekindDomain (W.ringOfIntegersFactor R p) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isDedekindDomain R K (AdjoinRoot (p : K[X])) _


instance isFractionRing_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsFractionRing (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isFractionRing_of_finite_extension R K (AdjoinRoot (p : K[X])) _


instance instIsTorsionFreeRingOfIntegersFactor (p : W.f.Factors) :
    Module.IsTorsionFree R (W.ringOfIntegersFactor R p) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap R (AdjoinRoot (p : K[X]))) := by
    rw [IsScalarTower.algebraMap_eq R K (AdjoinRoot (p : K[X]))]
    exact (algebraMap K (AdjoinRoot (p : K[X]))).injective.comp (IsFractionRing.injective R K)
  exact fun a b hab ↦ hinj (congrArg Subtype.val hab)


lemma valuation_algebraMap_eq [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) (z : K) :
    (w.under R).valuation K z ^ w.asIdeal.ramIdxU R =
      w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) :=
  HeightOneSpectrum.valuation_liesOver _ _ _ z


lemma valuation_algebraMap_le_one [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) {z : K}
    (hz : (w.under R).valuation K z ≤ 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) ≤ 1 := by
  rw [← W.valuation_algebraMap_eq R p w z]
  simpa using pow_le_pow_left' hz _


lemma under_notMem_of_notMem_primesAbove [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    {S : Set (HeightOneSpectrum R)} {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
    (hw : w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) : w.under R ∉ S :=
  fun hv ↦ hw ((HeightOneSpectrum.mem_primesAbove_iff R _ _ w).mpr hv)


lemma root_cubic_eq_zero (p : W.f.Factors) :
    AdjoinRoot.root (p : K[X]) ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ = 0 := by
  have hz : AdjoinRoot.mk (p : K[X]) W.f = 0 :=
    AdjoinRoot.mk_eq_zero.mpr p.dvd
  simpa [f, AdjoinRoot.algebraMap_eq] using hz


lemma deriv_root_mul_eq_discr_f (p : W.f.Factors) :
    (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄)
        * ((2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 - 6 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄) * AdjoinRoot.root (p : K[X]) ^ 2
          + (2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 3 - 7 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ + 9 * algebraMap K (AdjoinRoot (p : K[X])) W.a₆) * AdjoinRoot.root (p : K[X])
          + (algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ - 4 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ ^ 2 + 3 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₆)) =
      algebraMap K (AdjoinRoot (p : K[X])) W.f.discr := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr (AdjoinRoot.root (p : K[X]))
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero.mpr p.dvd, zero_mul,
    zero_add, derivative_f] at h
  simpa only [map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    AdjoinRoot.algebraMap_eq] using h


lemma mk_fCofactor_eq (p : W.f.Factors) (x : K) :
    AdjoinRoot.mk (p : K[X]) (W.fCofactor x) =
      AdjoinRoot.root (p : K[X]) ^ 2 + (algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₂) * AdjoinRoot.root (p : K[X]) + (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) := by
  simp only [fCofactor, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq]

variable [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
  {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
  (hW : W.IsIntegralAt ((w.under R).valuation K)) (hd : (w.under R).valuation K W.f.discr = 1)
  
  
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include hW in

lemma valuation_root_le_one : w.valuation (AdjoinRoot (p : K[X])) (AdjoinRoot.root (p : K[X])) ≤ 1 :=
  Valuation.le_one_of_root_cubic _
    (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄)
    (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.root_cubic_eq_zero p)


lemma valuation_algebraMap_eq_one {z : K} (hz : (w.under R).valuation K z = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) = 1 := by
  rw [← W.valuation_algebraMap_eq R p w z, hz, one_pow]


include hW hd in

lemma valuation_deriv_root_eq_one :
    w.valuation (AdjoinRoot (p : K[X])) (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1 :=
  Valuation.map_cubic_deriv_eq_one _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.valuation_root_le_one R p hW) (W.valuation_algebraMap_eq_one R p hd)
    (W.deriv_root_mul_eq_discr_f p)


include hW in

lemma valuation_projFactor_torsion_eq_one {x : K} (hx : W.f.eval x = 0)
    (hdx : (w.under R).valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x)) = 1 := by
  rw [W.mk_fCofactor_eq p x]
  refine Valuation.map_sub_add_cofactor_eq_one _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (by rw [← W.map_eval_f, hx, map_zero]) (W.root_cubic_eq_zero p) ?_
  simpa only [map_add, map_mul, map_pow, map_ofNat] using
    W.valuation_algebraMap_eq_one R p (w := w) hdx

end RingOfIntegers

section Core

variable [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (p : W.f.Factors)
  {x y : K} (h : W.Equation x y) (hx : W.f.eval x ≠ 0)
  (u : (AdjoinRoot (p : K[X]))ˣ)
  (hu : (u : AdjoinRoot (p : K[X])) =
    algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]))
  (w : HeightOneSpectrum (W.ringOfIntegersFactor R p))
  (hW : W.IsIntegralAt ((w.under R).valuation K))
  
  
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include h hx hu hW


lemma even_valuationOfNeZero_sub_root_of_one_lt
    (hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hx0 : algebraMap K (AdjoinRoot (p : K[X])) x ≠ 0 := (w.valuation (AdjoinRoot (p : K[X]))).ne_zero_iff.mp (zero_lt_one.trans hx').ne'
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hkey : w.valuation (AdjoinRoot (p : K[X])) u = w.valuation (AdjoinRoot (p : K[X])) (Units.mk0 _ (div_ne_zero hy0 hx0)) ^ 2 := by
    rw [hu, Units.val_mk0]
    exact Valuation.map_sub_eq_map_div_sq _ (W.valuation_algebraMap_le_one R p w hW.a₂)
      (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
      (W.valuation_root_le_one R p hW) hx' heq
  simpa using w.dvd_toAdd_valuationOfNeZero hkey

include hderiv in

lemma even_valuationOfNeZero_sub_root_of_le_one
    (hx' : w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x) ≤ 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hfac : (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X])) * (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + AdjoinRoot.root (p : K[X]) * algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]))
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 := by
    linear_combination -W.root_cubic_eq_zero p - heq
  rcases Valuation.map_sub_eq_one_or_eq_map_sq _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_root_le_one R p hW) hx' hderiv hfac with h1 | h1
  · simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1)
      (by rw [Units.val_one, map_one, one_pow, hu, h1])
  · simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := Units.mk0 _ hy0)
      (by simpa [hu] using h1)

include hderiv in

lemma even_valuationOfNeZero_sub_root :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  by_cases hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)
  · exact W.even_valuationOfNeZero_sub_root_of_one_lt R p h hx u hu w hW hx'
  · exact W.even_valuationOfNeZero_sub_root_of_le_one R p h hx u hu w hW hderiv
      (not_lt.mp hx')

end Core

section Selmer


variable [W.IsElliptic] [W.IsCharNeTwoNF]


lemma projFactor_mk_C_sub_X (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (AdjoinRoot.mk W.f (C x - X)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) := by
  rw [AdjoinRoot.projFactor_mk, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]


lemma projFactor_mk_C_sub_X_add_fCofactor (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p
        (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x) := by
  rw [AdjoinRoot.projFactor_mk, map_add, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))


noncomputable def selmerGroupFactor (p : W.f.Factors) :
    Subgroup (Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  IsDedekindDomain.selmerGroupAbove R (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])) S 2


noncomputable def selmerGroupPi :
    Subgroup ((p : W.f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  Subgroup.pi Set.univ (W.selmerGroupFactor R S)


noncomputable def selmerGroupA : Subgroup W.M :=
  (W.selmerGroupPi R S).comap
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).toMonoidHom

lemma mem_selmerGroupA_iff (m : W.M) :
    m ∈ W.selmerGroupA R S ↔ ∀ p : W.f.Factors,
      AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m p ∈
        W.selmerGroupFactor R S p := by
  simp [selmerGroupA, selmerGroupPi, Subgroup.mem_pi]


lemma mem_selmerGroupFactor_unit_iff (p : W.f.Factors) (u : (AdjoinRoot (p : K[X]))ˣ) :
    (QuotientGroup.mk u : Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p ↔
      ∀ w : HeightOneSpectrum (W.ringOfIntegersFactor R p),
        w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S →
          (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) :=
  forall₂_congr fun w _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff w 2 u


variable (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K)) (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)

include hS hSd in

lemma mem_selmerGroupFactor_of_eval_f_ne_zero {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) (p : W.f.Factors) :
    (((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R p hw
  refine W.even_valuationOfNeZero_sub_root R p h hx _ ?_ w (hS _ hv)
    (W.valuation_deriv_root_eq_one R p (hS _ hv) (hSd _ hv))
  exact W.projFactor_mk_C_sub_X x p

include hS hSd in

lemma mem_selmerGroupFactor_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0)
    (p : W.f.Factors) :
    (((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R p hw
  set u := ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
    (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit with hudef
  have hd1 : WithZero.exp (-1 : ℤ) ≤ (w.under R).valuation K W.f.discr := by
    rw [hSd _ hv]
    exact (WithZero.exp_le_exp.mpr (by lia)).trans_eq WithZero.exp_zero
  have hval : w.valuation (AdjoinRoot (p : K[X])) (u : AdjoinRoot (p : K[X])) = 1 := by
    rw [hudef, IsUnit.unit_spec, W.projFactor_mk_C_sub_X_add_fCofactor x p]
    exact W.valuation_projFactor_torsion_eq_one R p (hS _ hv) hx
      (W.valuation_deriv_eval_eq_one hx (hS _ hv) hd1)
  simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1) (by simp [hval])

section

variable [DecidableEq K]

include hS hSd in

lemma μX_component_mem_selmerGroupFactor {x y : K} (h : W.Equation x y) (p : W.f.Factors) :
    AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 (W.μX x) p ∈
      W.selmerGroupFactor R S p := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_eq_zero R S hS hSd hx p
  · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_ne_zero R S hS hSd h hx p

include hS hSd in

theorem range_μ_le_selmerGroupA : (μ (W := W)).range ≤ W.selmerGroupA R S := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero]; exact one_mem _
  | .some x y h =>
    rw [μ₀_some, mem_selmerGroupA_iff]
    exact fun p ↦ W.μX_component_mem_selmerGroupFactor R S hS hSd h.1 p

end


section Step7

variable [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ]


theorem finite_selmerGroupFactor (hS : S.Finite) (p : W.f.Factors) :
    Finite (W.selmerGroupFactor R S p) :=
  finite_selmerGroup (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X]))
    (HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) 2
    (HeightOneSpectrum.primesAbove_finite R (W.ringOfIntegersFactor R p) hS)


theorem finite_selmerGroupA (hS : S.Finite) : Finite (W.selmerGroupA R S) := by
  have := Polynomial.Factors.finite W.f_ne_zero
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  have : Finite (W.selmerGroupPi R S) := Subgroup.instFinitePi
  exact Subgroup.finite_comap_of_injective
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (W.selmerGroupPi R S)

variable [DecidableEq K]

include R in

theorem finite_index_range_nsmulAddMonoidHom_two :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  rw [finite_index_range_nsmulAddMonoidHom_two_iff]
  have := W.finite_selmerGroupA R (W.badPrimes R) (W.finite_badPrimes R)
  exact ((W.selmerGroupA R (W.badPrimes R) : Set W.M).toFinite.subset
    (W.range_μ_le_selmerGroupA R (W.badPrimes R)
      (fun _ hv ↦ W.isIntegralAt_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_discr_eq_one_of_notMem_badPrimes R hv))).to_subtype

end Step7

end Selmer

end WeierstrassCurve.Affine

end
end M5
section M6


section


namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F}

section Northcott

open Height

variable [AdmissibleAbsValues F] [Northcott (logHeight₁ (K := F))] [DecidableEq F]
  [W.toAffine.IsElliptic]


theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.mwHeight := by
    rw [Point.mwHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (W.finite_index_range_nsmulAddMonoidHom_two R) H₂ hC


theorem fg_point_of_variableChange (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (C : VariableChange F) [(C • W).IsCharNeTwoNF]
    [(p : (C • W).toAffine.f.Factors) →
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor R p))]
    [(p : (C • W).toAffine.f.Factors) →
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have := fg_point (W := (C • W).toAffine) R
  exact AddGroup.fg_of_surjective (f := (Point.equivVariableChange W C).toAddMonoidHom)
    (Point.equivVariableChange W C).surjective

end Northcott

section NumberField

open _root_.NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F}
  [W.toAffine.IsElliptic]


theorem fg_point_of_numberField : IsAddFG W.Point := by
  have := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨C, hC⟩ := exists_variableChange_isCharNeTwoNF (W := W)
  have (p : (C • W).toAffine.f.Factors) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)) :=
    _root_.NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : Polynomial F))
  have (p : (C • W).toAffine.f.Factors) :
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    _root_.NumberField.fg_units_integralClosure F (AdjoinRoot (p : Polynomial F))
  exact fg_point_of_variableChange (𝓞 F) C

end NumberField

end WeierstrassCurve.Affine

end
end M6


namespace PrimalityCert

/- ### Part 1A: Chunk-checked binary modular exponentiation & Pocklington primality test -/

def bitsValMSB (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => bitsValMSB (2 * acc + if b then 1 else 0) bs

def bitsValChunks {α : Type*} (acc : ℕ) : List (List Bool × α) → ℕ
  | [] => acc
  | (bs, _) :: rest => bitsValChunks (bitsValMSB acc bs) rest

def modPowMSB (a N acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs =>
    let sq := (acc * acc) % N
    let nxt := if b then (sq * a) % N else sq
    modPowMSB a N nxt bs

lemma modPowMSB_coe (a N : ℕ) :
    ∀ (bs : List Bool) (acc e : ℕ),
      ((acc : ℕ) : ZMod N) = (a : ZMod N) ^ e →
      ((modPowMSB a N acc bs : ℕ) : ZMod N) = (a : ZMod N) ^ bitsValMSB e bs
  | [], acc, e, h => h
  | b :: bs, acc, e, h => by
    simp only [modPowMSB, bitsValMSB]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · apply modPowMSB_coe a N bs _ (2 * e)
      rw [ZMod.natCast_mod, Nat.cast_mul, h, ← pow_add, ← two_mul]
    · apply modPowMSB_coe a N bs _ (2 * e + 1)
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, h,
        ← pow_add, ← two_mul, pow_succ]

def checkModPowChunks (a N cur target : ℕ) : List (List Bool × ℕ) → Bool
  | [] => cur == target
  | (bs, nxt) :: rest =>
    (modPowMSB a N cur bs == nxt) && checkModPowChunks a N nxt target rest

lemma checkModPowChunks_coe (a N target : ℕ) :
    ∀ (chunks : List (List Bool × ℕ)) (cur e : ℕ),
      ((cur : ℕ) : ZMod N) = (a : ZMod N) ^ e →
      checkModPowChunks a N cur target chunks = true →
      ((target : ℕ) : ZMod N) = (a : ZMod N) ^ bitsValChunks e chunks
  | [], cur, e, hcur, hchk => by
    simp only [checkModPowChunks, beq_iff_eq] at hchk
    rwa [← hchk]
  | (bs, nxt) :: rest, cur, e, hcur, hchk => by
    simp only [checkModPowChunks, Bool.and_eq_true, beq_iff_eq] at hchk
    have hnxt : ((nxt : ℕ) : ZMod N) = (a : ZMod N) ^ bitsValMSB e bs :=
      hchk.1 ▸ modPowMSB_coe a N bs cur e hcur
    exact checkModPowChunks_coe a N target rest nxt (bitsValMSB e bs) hnxt hchk.2

lemma prime_of_order_dvd_sub_one {N F : ℕ} (hN : 2 ≤ N) (hF : N < F ^ 2)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ N → F ∣ p - 1) : N.Prime := by
  by_contra hnp
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hle : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have hFp : F ∣ N.minFac - 1 := hdiv N.minFac hp hdvd
  have hpos : 0 < N.minFac - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hFle : F ≤ N.minFac - 1 := Nat.le_of_dvd hpos hFp
  have hFlt : F < N.minFac := by omega
  have : F ^ 2 < N.minFac ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

lemma coprime_of_bezout {a N u v : ℕ} (h : u * a = v * N + 1)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) : ¬ p ∣ a := by
  intro hpa
  have h1 : p ∣ u * a := dvd_mul_of_dvd_right hpa u
  have h2 : p ∣ v * N := dvd_mul_of_dvd_right hpN v
  rw [h] at h1
  have h3 : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact hp.not_dvd_one h3

lemma prime_pow_dvd_sub_one_of_witness {N a q e rQ u v : ℕ} (hq : q.Prime) (hN : 2 ≤ N)
    (chN chQ : List (List Bool × ℕ))
    (hchN : bitsValChunks 0 chN = N - 1) (hchQ : bitsValChunks 0 chQ = (N - 1) / q)
    (hpow : checkModPowChunks a N (1 % N) 1 chN = true)
    (hpowQ : checkModPowChunks a N (1 % N) rQ chQ = true)
    (hqe : q ^ e ∣ N - 1)
    (hbez : u * (rQ + N - 1) = v * N + 1)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) : q ^ e ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ∀ m : ℕ, ZMod.castHom hpN (ZMod p) (m : ZMod N) = (m : ZMod p) :=
    fun m => map_natCast (ZMod.castHom hpN (ZMod p)) m
  have h1mod : (((1 % N : ℕ) : ZMod N)) = (a : ZMod N) ^ 0 := by simp
  have haN : (a : ZMod N) ^ (N - 1) = 1 := by
    have h := checkModPowChunks_coe a N 1 chN (1 % N) 0 h1mod hpow
    rw [hchN] at h; simpa using h.symm
  have hap : (a : ZMod p) ^ (N - 1) = 1 := by
    have h := congrArg (ZMod.castHom hpN (ZMod p)) haN
    rw [map_pow, hcast, map_one] at h
    exact h
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hN1 : N - 1 ≠ 0 := by omega
    rw [h0, zero_pow hN1] at hap
    exact zero_ne_one hap
  let u₀ : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha0
  have huN : u₀ ^ (N - 1) = 1 := Units.ext (by simpa [u₀] using hap)
  have hord_dvd_N : orderOf u₀ ∣ N - 1 := orderOf_dvd_of_pow_eq_one huN
  have hord_dvd_p : orderOf u₀ ∣ p - 1 := by
    have h := orderOf_dvd_card (x := u₀)
    rwa [ZMod.card_units] at h
  have hne1 : u₀ ^ ((N - 1) / q) ≠ 1 := by
    intro h1
    have h1' : (a : ZMod p) ^ ((N - 1) / q) = 1 := congrArg Units.val h1
    have hrQ : ((rQ : ℕ) : ZMod p) = 1 := by
      have h0 := checkModPowChunks_coe a N rQ chQ (1 % N) 0 h1mod hpowQ
      rw [hchQ] at h0
      have h := congrArg (ZMod.castHom hpN (ZMod p)) h0
      rw [hcast, map_pow, hcast, h1'] at h
      exact h
    have hp_dvd_sub : p ∣ rQ + N - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hge : 1 ≤ rQ + N := by omega
      rw [Nat.cast_sub hge, Nat.cast_add, hrQ, (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      simp
    exact coprime_of_bezout hbez hp hpN hp_dvd_sub
  have hndvd : ¬ orderOf u₀ ∣ (N - 1) / q := fun hd => hne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hqe_dvd_ord : q ^ e ∣ orderOf u₀ := by
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    have hN1pos : 0 < N - 1 := by omega
    have hordpos : 0 < orderOf u₀ := orderOf_pos u₀
    have hq_dvd_N1 : q ∣ N - 1 := dvd_trans (dvd_pow_self q he0) hqe
    have hval_ge : (N - 1).factorization q ≤ (orderOf u₀).factorization q := by
      by_contra hlt
      push Not at hlt
      apply hndvd
      have hdivpos : 0 < (N - 1) / q := Nat.div_pos (Nat.le_of_dvd hN1pos hq_dvd_N1) hq.pos
      rw [← Nat.factorization_le_iff_dvd hordpos.ne' hdivpos.ne']
      intro r
      rw [Nat.factorization_div hq_dvd_N1, Finsupp.tsub_apply, hq.factorization]
      by_cases hr : r = q
      · subst hr; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_apply, if_neg (Ne.symm hr), tsub_zero]
        exact (Nat.factorization_le_iff_dvd hordpos.ne' hN1pos.ne').mpr hord_dvd_N r
    have hqe_val : e ≤ (N - 1).factorization q := by
      have h := (Nat.factorization_le_iff_dvd (pow_ne_zero e hq.ne_zero) hN1pos.ne').mpr hqe q
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization_self, mul_one] at h
      exact h
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero e hq.ne_zero) hordpos.ne']
    intro r
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization]
    by_cases hr : r = q
    · subst hr; rw [Finsupp.single_eq_same, mul_one]; omega
    · rw [Finsupp.single_apply, if_neg (Ne.symm hr), mul_zero]; exact Nat.zero_le _
  exact dvd_trans hqe_dvd_ord hord_dvd_p

lemma prime_of_pocklington1 {N a q e rQ u v : ℕ} (hN : 2 ≤ N) (hq : q.Prime)
    (chN chQ : List (List Bool × ℕ))
    (hchN : bitsValChunks 0 chN = N - 1) (hchQ : bitsValChunks 0 chQ = (N - 1) / q)
    (hF : N < (q ^ e) ^ 2) (hqe : (N - 1) % (q ^ e) = 0)
    (hpow : checkModPowChunks a N (1 % N) 1 chN = true)
    (hpowQ : checkModPowChunks a N (1 % N) rQ chQ = true)
    (hbez : u * (rQ + N - 1) = v * N + 1) : N.Prime :=
  prime_of_order_dvd_sub_one hN hF fun _ hp hpN =>
    prime_pow_dvd_sub_one_of_witness hq hN chN chQ hchN hchQ hpow hpowQ
      (Nat.dvd_of_mod_eq_zero hqe) hbez hp hpN

lemma prime_of_pocklington2 {N a q₁ e₁ q₂ e₂ rQ₁ rQ₂ u₁ v₁ u₂ v₂ : ℕ} (hN : 2 ≤ N)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (chN chQ₁ chQ₂ : List (List Bool × ℕ))
    (hchN : bitsValChunks 0 chN = N - 1)
    (hchQ₁ : bitsValChunks 0 chQ₁ = (N - 1) / q₁)
    (hchQ₂ : bitsValChunks 0 chQ₂ = (N - 1) / q₂)
    (hF : N < (q₁ ^ e₁ * q₂ ^ e₂) ^ 2)
    (hqe₁ : (N - 1) % (q₁ ^ e₁) = 0) (hqe₂ : (N - 1) % (q₂ ^ e₂) = 0)
    (hpow : checkModPowChunks a N (1 % N) 1 chN = true)
    (hpowQ₁ : checkModPowChunks a N (1 % N) rQ₁ chQ₁ = true)
    (hpowQ₂ : checkModPowChunks a N (1 % N) rQ₂ chQ₂ = true)
    (hbez₁ : u₁ * (rQ₁ + N - 1) = v₁ * N + 1)
    (hbez₂ : u₂ * (rQ₂ + N - 1) = v₂ * N + 1) : N.Prime := by
  refine prime_of_order_dvd_sub_one hN hF fun p hp hpN => ?_
  have h1 := prime_pow_dvd_sub_one_of_witness hq₁ hN chN chQ₁ hchN hchQ₁ hpow hpowQ₁
    (Nat.dvd_of_mod_eq_zero hqe₁) hbez₁ hp hpN
  have h2 := prime_pow_dvd_sub_one_of_witness hq₂ hN chN chQ₂ hchN hchQ₂ hpow hpowQ₂
    (Nat.dvd_of_mod_eq_zero hqe₂) hbez₂ hp hpN
  have hcop : Nat.Coprime (q₁ ^ e₁) (q₂ ^ e₂) :=
    ((hq₁.coprime_iff_not_dvd.mpr fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp h)).pow_left e₁).pow_right e₂
  exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

/- ### Part 1B: Chunk-checked inversion-free Jacobian ECPP verifier -/

def ecDbl (N A : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := P
  let Y2 := (Y * Y) % N
  let S := (4 * X * Y2) % N
  let Z2 := (Z * Z) % N
  let Z4 := (Z2 * Z2) % N
  let M := (3 * X * X + A * Z4) % N
  let X3 := (M * M + 2 * N - (2 * S) % N) % N
  let Y3 := (M * ((S + N - X3 % N) % N) + N - (8 * Y2 * Y2) % N) % N
  let Z3 := (2 * Y * Z) % N
  (X3, Y3, Z3)

def ecAdd (N : ℕ) (P₁ P₂ : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X₁, Y₁, Z₁) := P₁
  let (X₂, Y₂, Z₂) := P₂
  let Z1_2 := (Z₁ * Z₁) % N
  let Z2_2 := (Z₂ * Z₂) % N
  let U₁ := (X₁ * Z2_2) % N
  let U₂ := (X₂ * Z1_2) % N
  let S₁ := (Y₁ * ((Z₂ * Z2_2) % N)) % N
  let S₂ := (Y₂ * ((Z₁ * Z1_2) % N)) % N
  let H := (U₂ + N - U₁ % N) % N
  let R := (S₂ + N - S₁ % N) % N
  let H2 := (H * H) % N
  let H3 := (H * H2) % N
  let U1H2 := (U₁ * H2) % N
  let X3 := (R * R + 2 * N - (H3 + 2 * U1H2) % N) % N
  let Y3 := (R * ((U1H2 + N - X3 % N) % N) + N - (S₁ * H3) % N) % N
  let Z3 := (H * ((Z₁ * Z₂) % N)) % N
  (X3, Y3, Z3)

def ecMulJacAux (N A : ℕ) (base : ℕ × ℕ × ℕ) (acc : ℕ × ℕ × ℕ) : List Bool → ℕ × ℕ × ℕ
  | [] => acc
  | b :: bs =>
    let dbl := ecDbl N A acc
    let next := if b then ecAdd N dbl base else dbl
    ecMulJacAux N A base next bs

def checkEcMulChunks (N A : ℕ) (base cur target : ℕ × ℕ × ℕ) :
    List (List Bool × (ℕ × ℕ × ℕ)) → Bool
  | [] => cur == target
  | (bs, nxt) :: rest =>
    (ecMulJacAux N A base cur bs == nxt) && checkEcMulChunks N A base nxt target rest

section ECPPSound

private abbrev Ep (A B p : ℕ) : WeierstrassCurve.Affine (ZMod p) :=
  ⟨0, 0, 0, (A : ZMod p), (B : ZMod p)⟩

private def JacRep (p A B : ℕ) [Fact p.Prime] (P : ℕ × ℕ × ℕ) (Q : (Ep A B p).Point) : Prop :=
  (P.2.2 : ZMod p) ≠ 0 →
    ∃ h : (Ep A B p).Nonsingular ((P.1 : ZMod p) / (P.2.2 : ZMod p) ^ 2)
      ((P.2.1 : ZMod p) / (P.2.2 : ZMod p) ^ 3),
      Q = .some ((P.1 : ZMod p) / (P.2.2 : ZMod p) ^ 2)
        ((P.2.1 : ZMod p) / (P.2.2 : ZMod p) ^ 3) h

private lemma cast_mod_of_dvd {N p : ℕ} (hpN : p ∣ N) (m : ℕ) :
    ((m % N : ℕ) : ZMod p) = (m : ZMod p) := by
  have h := congrArg (ZMod.castHom hpN (ZMod p)) (ZMod.natCast_mod m N)
  rw [map_natCast, map_natCast] at h
  exact h

private lemma cast_sub_mod {N p : ℕ} (hpN : p ∣ N) (hNpos : 0 < N) (a b : ℕ) :
    (((a + N - b % N) % N : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hle : b % N ≤ a + N := by have := Nat.mod_lt b hNpos; omega
  have hNp : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  rw [cast_mod_of_dvd hpN, Nat.cast_sub hle, Nat.cast_add, hNp, add_zero, cast_mod_of_dvd hpN]

private lemma cast_twoN_sub_mod {N p : ℕ} (hpN : p ∣ N) (hNpos : 0 < N) (a b : ℕ) :
    (((a + 2 * N - b % N) % N : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hle : b % N ≤ a + 2 * N := by have := Nat.mod_lt b hNpos; omega
  have hNp : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  rw [cast_mod_of_dvd hpN, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, hNp,
    mul_zero, add_zero, cast_mod_of_dvd hpN]

private lemma exists_some_of_eq {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    {x₁ y₁ x₂ y₂ : F} {h₂ : W.Nonsingular x₂ y₂} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    ∃ h₁ : W.Nonsingular x₁ y₁,
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
  subst hx hy; exact ⟨h₂, rfl⟩

private lemma ecDbl_sound {N A B p : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hNpos : 0 < N)
    {P : ℕ × ℕ × ℕ} {Q : (Ep A B p).Point}
    (hQ : JacRep p A B P Q) : JacRep p A B (ecDbl N A P) (Q + Q) := by
  rcases P with ⟨X, Y, Z⟩
  intro hZ3
  simp only [ecDbl] at hZ3 ⊢
  rw [cast_mod_of_dvd hpN] at hZ3
  push_cast at hZ3
  have h2 : (2 : ZMod p) ≠ 0 := fun h => hZ3 (by simp [h])
  have hY : (Y : ZMod p) ≠ 0 := fun h => hZ3 (by simp [h])
  have hZ : (Z : ZMod p) ≠ 0 := fun h => hZ3 (by simp [h])
  obtain ⟨hns, rfl⟩ := hQ hZ
  have hyne : (Y : ZMod p) / (Z : ZMod p) ^ 3 ≠
      (Ep A B p).negY ((X : ZMod p) / (Z : ZMod p) ^ 2) ((Y : ZMod p) / (Z : ZMod p) ^ 3) := by
    simp only [WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    intro h
    have h2y : (2 : ZMod p) * ((Y : ZMod p) / (Z : ZMod p) ^ 3) = 0 := by linear_combination h
    exact mul_ne_zero h2 (div_ne_zero hY (pow_ne_zero 3 hZ)) h2y
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
  set Y2 := (Y * Y) % N
  set S := (4 * X * Y2) % N
  set Z2 := (Z * Z) % N
  set Z4 := (Z2 * Z2) % N
  set M := (3 * X * X + A * Z4) % N
  set X3 := (M * M + 2 * N - (2 * S) % N) % N
  set Y3 := (M * ((S + N - X3 % N) % N) + N - (8 * Y2 * Y2) % N) % N
  set Z3 := (2 * Y * Z) % N
  have hY2c : (Y2 : ZMod p) = (Y : ZMod p) ^ 2 := by
    simp only [Y2, cast_mod_of_dvd hpN, Nat.cast_mul]; ring
  have hSc : (S : ZMod p) = 4 * (X : ZMod p) * (Y : ZMod p) ^ 2 := by
    simp only [S, cast_mod_of_dvd hpN, Nat.cast_mul, Nat.cast_ofNat, hY2c]
  have hZ4c : (Z4 : ZMod p) = (Z : ZMod p) ^ 4 := by
    simp only [Z4, Z2, cast_mod_of_dvd hpN, Nat.cast_mul]; ring
  have hMc : (M : ZMod p) = 3 * (X : ZMod p) ^ 2 + (A : ZMod p) * (Z : ZMod p) ^ 4 := by
    simp only [M, cast_mod_of_dvd hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hZ4c]; ring
  have hZ3c : (Z3 : ZMod p) = 2 * (Y : ZMod p) * (Z : ZMod p) := by
    simp only [Z3, cast_mod_of_dvd hpN, Nat.cast_mul, Nat.cast_ofNat]
  have hX3c : (X3 : ZMod p) = (M : ZMod p) ^ 2 - 2 * (S : ZMod p) := by
    simp only [X3, cast_twoN_sub_mod hpN hNpos, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hY3c : (Y3 : ZMod p) = (M : ZMod p) * ((S : ZMod p) - (X3 : ZMod p)) - 8 * (Y : ZMod p) ^ 4 := by
    simp only [Y3, cast_sub_mod hpN hNpos, Nat.cast_mul, Nat.cast_ofNat, hY2c]; ring
  have h11 : (1 + 1 : ZMod p) ≠ 0 := by rwa [show (1 + 1 : ZMod p) = 2 by ring]
  have hXeq : (X3 : ZMod p) / (Z3 : ZMod p) ^ 2 =
      (Ep A B p).addX ((X : ZMod p) / (Z : ZMod p) ^ 2) ((X : ZMod p) / (Z : ZMod p) ^ 2)
        ((Ep A B p).slope ((X : ZMod p) / (Z : ZMod p) ^ 2) ((X : ZMod p) / (Z : ZMod p) ^ 2)
          ((Y : ZMod p) / (Z : ZMod p) ^ 3) ((Y : ZMod p) / (Z : ZMod p) ^ 3)) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      zero_mul, sub_zero, add_zero, sub_neg_eq_add, hX3c, hMc, hSc, hZ3c]
    field
  have hYeq : (Y3 : ZMod p) / (Z3 : ZMod p) ^ 3 =
      (Ep A B p).addY ((X : ZMod p) / (Z : ZMod p) ^ 2) ((X : ZMod p) / (Z : ZMod p) ^ 2)
        ((Y : ZMod p) / (Z : ZMod p) ^ 3)
        ((Ep A B p).slope ((X : ZMod p) / (Z : ZMod p) ^ 2) ((X : ZMod p) / (Z : ZMod p) ^ 2)
          ((Y : ZMod p) / (Z : ZMod p) ^ 3) ((Y : ZMod p) / (Z : ZMod p) ^ 3)) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      zero_mul, sub_zero, add_zero, sub_neg_eq_add, hY3c, hX3c, hMc, hSc, hZ3c]
    field
  exact exists_some_of_eq hXeq hYeq

private lemma ecAdd_sound {N A B p : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hNpos : 0 < N)
    {P₁ P₂ : ℕ × ℕ × ℕ} {Q₁ Q₂ : (Ep A B p).Point}
    (hQ₁ : JacRep p A B P₁ Q₁) (hQ₂ : JacRep p A B P₂ Q₂) :
    JacRep p A B (ecAdd N P₁ P₂) (Q₁ + Q₂) := by
  rcases P₁ with ⟨X₁, Y₁, Z₁⟩
  rcases P₂ with ⟨X₂, Y₂, Z₂⟩
  intro hZ3
  simp only [ecAdd] at hZ3 ⊢
  set Z1_2 := (Z₁ * Z₁) % N
  set Z2_2 := (Z₂ * Z₂) % N
  set U₁ := (X₁ * Z2_2) % N
  set U₂ := (X₂ * Z1_2) % N
  set S₁ := (Y₁ * ((Z₂ * Z2_2) % N)) % N
  set S₂ := (Y₂ * ((Z₁ * Z1_2) % N)) % N
  set H := (U₂ + N - U₁ % N) % N
  set R := (S₂ + N - S₁ % N) % N
  set H2 := (H * H) % N
  set H3 := (H * H2) % N
  set U1H2 := (U₁ * H2) % N
  set X3 := (R * R + 2 * N - (H3 + 2 * U1H2) % N) % N
  set Y3 := (R * ((U1H2 + N - X3 % N) % N) + N - (S₁ * H3) % N) % N
  set Z3 := (H * ((Z₁ * Z₂) % N)) % N
  have hU1c : (U₁ : ZMod p) = (X₁ : ZMod p) * (Z₂ : ZMod p) ^ 2 := by
    simp only [U₁, Z2_2, cast_mod_of_dvd hpN, Nat.cast_mul]; ring
  have hU2c : (U₂ : ZMod p) = (X₂ : ZMod p) * (Z₁ : ZMod p) ^ 2 := by
    simp only [U₂, Z1_2, cast_mod_of_dvd hpN, Nat.cast_mul]; ring
  have hS1c : (S₁ : ZMod p) = (Y₁ : ZMod p) * (Z₂ : ZMod p) ^ 3 := by
    simp only [S₁, Z2_2, cast_mod_of_dvd hpN, Nat.cast_mul]; ring
  have hS2c : (S₂ : ZMod p) = (Y₂ : ZMod p) * (Z₁ : ZMod p) ^ 3 := by
    simp only [S₂, Z1_2, cast_mod_of_dvd hpN, Nat.cast_mul]; ring
  have hHc : (H : ZMod p) = (U₂ : ZMod p) - (U₁ : ZMod p) := by
    simp only [H, cast_sub_mod hpN hNpos]
  have hRc : (R : ZMod p) = (S₂ : ZMod p) - (S₁ : ZMod p) := by
    simp only [R, cast_sub_mod hpN hNpos]
  have hH2c : (H2 : ZMod p) = (H : ZMod p) ^ 2 := by
    simp only [H2, cast_mod_of_dvd hpN, Nat.cast_mul]; ring
  have hH3c : (H3 : ZMod p) = (H : ZMod p) ^ 3 := by
    simp only [H3, cast_mod_of_dvd hpN, Nat.cast_mul, hH2c]; ring
  have hU1H2c : (U1H2 : ZMod p) = (U₁ : ZMod p) * (H : ZMod p) ^ 2 := by
    simp only [U1H2, cast_mod_of_dvd hpN, Nat.cast_mul, hH2c]
  have hZ3c : (Z3 : ZMod p) = (H : ZMod p) * (Z₁ : ZMod p) * (Z₂ : ZMod p) := by
    simp only [Z3, cast_mod_of_dvd hpN, Nat.cast_mul]; ring
  have hX3c : (X3 : ZMod p) = (R : ZMod p) ^ 2 - (H : ZMod p) ^ 3 - 2 * (U₁ : ZMod p) * (H : ZMod p) ^ 2 := by
    simp only [X3, cast_twoN_sub_mod hpN hNpos, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      hH3c, hU1H2c]; ring
  have hY3c : (Y3 : ZMod p) = (R : ZMod p) * ((U₁ : ZMod p) * (H : ZMod p) ^ 2 - (X3 : ZMod p)) -
      (S₁ : ZMod p) * (H : ZMod p) ^ 3 := by
    simp only [Y3, cast_sub_mod hpN hNpos, Nat.cast_mul, hU1H2c, hH3c]
  have hZ3' : (H : ZMod p) * (Z₁ : ZMod p) * (Z₂ : ZMod p) ≠ 0 := by rwa [← hZ3c]
  have hH0 : (H : ZMod p) ≠ 0 := fun h => hZ3' (by simp [h])
  have hZ1 : (Z₁ : ZMod p) ≠ 0 := fun h => hZ3' (by simp [h])
  have hZ2 : (Z₂ : ZMod p) ≠ 0 := fun h => hZ3' (by simp [h])
  obtain ⟨hns₁, rfl⟩ := hQ₁ hZ1
  obtain ⟨hns₂, rfl⟩ := hQ₂ hZ2
  have hxne : (X₁ : ZMod p) / (Z₁ : ZMod p) ^ 2 ≠ (X₂ : ZMod p) / (Z₂ : ZMod p) ^ 2 := by
    intro h
    apply hH0
    have h' := (div_eq_div_iff (pow_ne_zero 2 hZ1) (pow_ne_zero 2 hZ2)).mp h
    rw [hHc, hU2c, hU1c]
    linear_combination -h'
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  have hsub : (X₁ : ZMod p) / (Z₁ : ZMod p) ^ 2 - (X₂ : ZMod p) / (Z₂ : ZMod p) ^ 2 ≠ 0 :=
    sub_ne_zero.mpr hxne
  have hH0' : (X₂ : ZMod p) * (Z₁ : ZMod p) ^ 2 - (X₁ : ZMod p) * (Z₂ : ZMod p) ^ 2 ≠ 0 := by
    rwa [hHc, hU2c, hU1c] at hH0
  have hH1 : (Z₁ : ZMod p) ^ 2 * (X₂ : ZMod p) - (Z₂ : ZMod p) ^ 2 * (X₁ : ZMod p) ≠ 0 := by
    intro h; apply hH0'; linear_combination h
  have hH2 : (Z₂ : ZMod p) ^ 2 * (X₁ : ZMod p) - (Z₁ : ZMod p) ^ 2 * (X₂ : ZMod p) ≠ 0 := by
    intro h; apply hH0'; linear_combination -h
  have hXeq : (X3 : ZMod p) / (Z3 : ZMod p) ^ 2 =
      (Ep A B p).addX ((X₁ : ZMod p) / (Z₁ : ZMod p) ^ 2) ((X₂ : ZMod p) / (Z₂ : ZMod p) ^ 2)
        ((Ep A B p).slope ((X₁ : ZMod p) / (Z₁ : ZMod p) ^ 2) ((X₂ : ZMod p) / (Z₂ : ZMod p) ^ 2)
          ((Y₁ : ZMod p) / (Z₁ : ZMod p) ^ 3) ((Y₂ : ZMod p) / (Z₂ : ZMod p) ^ 3)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne]
    simp only [WeierstrassCurve.Affine.addX, zero_mul, add_zero, sub_zero,
      hX3c, hZ3c, hRc, hHc, hU1c, hU2c, hS1c, hS2c]
    field
  have hYeq : (Y3 : ZMod p) / (Z3 : ZMod p) ^ 3 =
      (Ep A B p).addY ((X₁ : ZMod p) / (Z₁ : ZMod p) ^ 2) ((X₂ : ZMod p) / (Z₂ : ZMod p) ^ 2)
        ((Y₁ : ZMod p) / (Z₁ : ZMod p) ^ 3)
        ((Ep A B p).slope ((X₁ : ZMod p) / (Z₁ : ZMod p) ^ 2) ((X₂ : ZMod p) / (Z₂ : ZMod p) ^ 2)
          ((Y₁ : ZMod p) / (Z₁ : ZMod p) ^ 3) ((Y₂ : ZMod p) / (Z₂ : ZMod p) ^ 3)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      zero_mul, sub_zero, add_zero, hY3c, hX3c, hZ3c, hRc, hHc, hU1c, hU2c, hS1c, hS2c]
    field
  exact exists_some_of_eq hXeq hYeq

private lemma ecMulJacAux_sound {N A B p : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hNpos : 0 < N)
    {base : ℕ × ℕ × ℕ} {Q : (Ep A B p).Point} (hbase : JacRep p A B base Q) :
    ∀ (bs : List Bool) (acc : ℕ × ℕ × ℕ) (m : ℕ),
      JacRep p A B acc (m • Q) →
      JacRep p A B (ecMulJacAux N A base acc bs) (bitsValMSB m bs • Q)
  | [], acc, m, hacc => hacc
  | b :: bs, acc, m, hacc => by
    simp only [ecMulJacAux, bitsValMSB]
    have hdbl : JacRep p A B (ecDbl N A acc) ((2 * m) • Q) := by
      have h := ecDbl_sound hpN hNpos hacc
      rw [← two_nsmul, ← mul_nsmul, mul_comm m 2] at h
      exact h
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · exact ecMulJacAux_sound hpN hNpos hbase bs (ecDbl N A acc) (2 * m) hdbl
    · have hadd : JacRep p A B (ecAdd N (ecDbl N A acc) base) ((2 * m + 1) • Q) := by
        have h := ecAdd_sound hpN hNpos hdbl hbase
        rwa [succ_nsmul]
      exact ecMulJacAux_sound hpN hNpos hbase bs (ecAdd N (ecDbl N A acc) base) (2 * m + 1) hadd

private lemma checkEcMulChunks_sound {N A B p : ℕ} [Fact p.Prime] (hpN : p ∣ N) (hNpos : 0 < N)
    {base : ℕ × ℕ × ℕ} {Q : (Ep A B p).Point} (hbase : JacRep p A B base Q)
    (target : ℕ × ℕ × ℕ) :
    ∀ (chunks : List (List Bool × (ℕ × ℕ × ℕ))) (cur : ℕ × ℕ × ℕ) (m : ℕ),
      JacRep p A B cur (m • Q) →
      checkEcMulChunks N A base cur target chunks = true →
      JacRep p A B target (bitsValChunks m chunks • Q)
  | [], cur, m, hcur, hchk => by
    simp only [checkEcMulChunks, beq_iff_eq] at hchk
    rwa [← hchk]
  | (bs, nxt) :: rest, cur, m, hcur, hchk => by
    simp only [checkEcMulChunks, Bool.and_eq_true, beq_iff_eq] at hchk
    have hnxt : JacRep p A B nxt (bitsValMSB m bs • Q) :=
      hchk.1 ▸ ecMulJacAux_sound hpN hNpos hbase bs cur m hcur
    exact checkEcMulChunks_sound hpN hNpos hbase target rest nxt (bitsValMSB m bs) hnxt hchk.2

private lemma card_Ep_le (A B p : ℕ) [Fact p.Prime] :
    Finite (Ep A B p).Point ∧ Nat.card (Ep A B p).Point ≤ 2 * p + 1 := by
  classical
  let e : (Ep A B p).Point ≃ Option {xy : ZMod p × ZMod p // (Ep A B p).Nonsingular xy.1 xy.2} :=
    { toFun := fun P => match P with | .zero => none | .some x y h => some ⟨(x, y), h⟩
      invFun := fun o => match o with | none => .zero | some ⟨⟨x, y⟩, h⟩ => .some x y h
      left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
      right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl }
  have hfin : Finite (Ep A B p).Point := Finite.of_equiv _ e.symm
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]
  have hle : Fintype.card {xy : ZMod p × ZMod p // (Ep A B p).Nonsingular xy.1 xy.2} ≤ 2 * p := by
    calc Fintype.card {xy : ZMod p × ZMod p // (Ep A B p).Nonsingular xy.1 xy.2}
        ≤ (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
            xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p))).card := by
          rw [Fintype.card_subtype]
          apply Finset.card_le_card
          intro ⟨x, y⟩ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
          have heq := ((Ep A B p).equation_iff x y).mp h.1
          simp only [zero_mul, add_zero] at heq
          exact heq
      _ = ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p =>
            y ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p))).card := by
          rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _x : ZMod p, 2 := by
          apply Finset.sum_le_sum
          intro x _
          set c : ZMod p := x ^ 3 + (A : ZMod p) * x + (B : ZMod p)
          by_cases h : ∃ a : ZMod p, a ^ 2 = c
          · obtain ⟨a, ha⟩ := h
            exact (Finset.card_le_card (t := {a, -a}) fun y hy => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              have hsq : y ^ 2 = a ^ 2 := hy.trans ha.symm
              simpa [sq_eq_sq_iff_eq_or_eq_neg] using hsq).trans Finset.card_le_two
          · have : Finset.univ.filter (fun y : ZMod p => y ^ 2 = c) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun y _ hy => h ⟨y, hy⟩
            simp [this]
      _ = 2 * p := by simp [ZMod.card, mul_comm]
  omega

theorem prime_of_ecpp {N q k A B x y Xk Yk Zk Xm Ym Zm : ℕ}
    {u6 v6 ud vd uk vk um vm : ℕ}
    (chk chm : List (List Bool × (ℕ × ℕ × ℕ)))
    (hN : 4 ≤ N) (hq : q.Prime)
    (hchk_v : bitsValChunks 1 chk = k) (hchm_v : bitsValChunks 1 chm = q - 1)
    (hbez6 : u6 * 6 = v6 * N + 1)
    (hbezd : ud * (4 * A ^ 3 + 27 * B ^ 2) = vd * N + 1)
    (hbound : 4 * N < (q - 1) ^ 2)
    (hon : (y ^ 2 + 2 * N - (x ^ 3 + A * x + B) % N) % N = 0)
    (hkP : checkEcMulChunks N A (x, y, 1) (x, y, 1) (Xk, Yk, Zk) chk = true)
    (hbezk : uk * Zk = vk * N + 1)
    (hmP : checkEcMulChunks N A (Xk, Yk, Zk) (Xk, Yk, Zk) (Xm, Ym, Zm) chm = true)
    (hbezm : um * Zm = vm * N + 1)
    (hnegX : (Xm * (Zk * Zk % N)) % N = (Xk * (Zm * Zm % N)) % N)
    (hnegY : (Ym * ((Zk * (Zk * Zk % N)) % N) + Yk * ((Zm * (Zm * Zm % N)) % N)) % N = 0) :
    N.Prime := by
  by_contra hnp
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hNpos : 0 < N := by omega
  have hp2 : p ≠ 2 := fun h =>
    coprime_of_bezout hbez6 hp hpN (h ▸ (by decide : 2 ∣ 6))
  have hΔ : (Ep A B p).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    have hΔeq : (Ep A B p).Δ = -(16 : ZMod p) * ((4 * A ^ 3 + 27 * B ^ 2 : ℕ) : ZMod p) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      push_cast; ring
    rw [hΔeq]
    refine mul_ne_zero ?_ ?_
    · have h2p : (2 : ZMod p) ≠ 0 := by
        intro h0
        have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      have h16 : (-(16 : ZMod p)) = -((2 : ZMod p) ^ 4) := by ring
      rw [h16]; exact neg_ne_zero.mpr (pow_ne_zero 4 h2p)
    · intro h0
      exact coprime_of_bezout hbezd hp hpN ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have heq : (Ep A B p).Equation (x : ZMod p) (y : ZMod p) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [zero_mul, add_zero]
    have h0 : (((y ^ 2 + 2 * N - (x ^ 3 + A * x + B) % N) % N : ℕ) : ZMod p) = 0 := by
      rw [hon]; simp
    rw [cast_twoN_sub_mod hpN hNpos] at h0
    push_cast at h0
    linear_combination h0
  have hns : (Ep A B p).Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  let P : (Ep A B p).Point := .some (x : ZMod p) (y : ZMod p) hns
  have hrepP : JacRep p A B (x, y, 1) P := by
    intro _
    refine ⟨by simpa using hns, ?_⟩
    simp [P]
  have hrepkP : JacRep p A B (Xk, Yk, Zk) (k • P) := by
    have h := checkEcMulChunks_sound hpN hNpos hrepP (Xk, Yk, Zk) chk (x, y, 1) 1
      (by simpa using hrepP) hkP
    rwa [hchk_v] at h
  have hZk0 : (Zk : ZMod p) ≠ 0 := fun h0 =>
    coprime_of_bezout hbezk hp hpN ((ZMod.natCast_eq_zero_iff Zk p).mp h0)
  obtain ⟨hnsk, hkEq⟩ := hrepkP hZk0
  have hkP_ne : k • P ≠ 0 := by
    rw [hkEq]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hrepmP : JacRep p A B (Xm, Ym, Zm) ((q - 1) • (k • P)) := by
    have h := checkEcMulChunks_sound hpN hNpos hrepkP (Xm, Ym, Zm) chm (Xk, Yk, Zk) 1
      (by simpa using hrepkP) hmP
    rwa [hchm_v] at h
  have hZm0 : (Zm : ZMod p) ≠ 0 := fun h0 =>
    coprime_of_bezout hbezm hp hpN ((ZMod.natCast_eq_zero_iff Zm p).mp h0)
  obtain ⟨hnsm, hmEq⟩ := hrepmP hZm0
  have hxEq : (Xm : ZMod p) / (Zm : ZMod p) ^ 2 = (Xk : ZMod p) / (Zk : ZMod p) ^ 2 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hZm0) (pow_ne_zero 2 hZk0)]
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hnegX
    simp only [cast_mod_of_dvd hpN, Nat.cast_mul] at h
    linear_combination h
  have hyEq : (Ym : ZMod p) / (Zm : ZMod p) ^ 3 = -((Yk : ZMod p) / (Zk : ZMod p) ^ 3) := by
    rw [eq_neg_iff_add_eq_zero, div_add_div _ _ (pow_ne_zero 3 hZm0) (pow_ne_zero 3 hZk0),
      div_eq_zero_iff]
    left
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hnegY
    simp only [cast_mod_of_dvd hpN, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at h
    linear_combination h
  have hqP : q • (k • P) = 0 := by
    have hq1 : q = (q - 1) + 1 := by have := hq.two_le; omega
    rw [hq1, add_nsmul, one_nsmul, hmEq, hkEq]
    apply WeierstrassCurve.Affine.Point.add_of_Y_eq hxEq
    simp only [WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    exact hyEq
  have hord : addOrderOf (k • P) = q := addOrderOf_eq_prime hqP hkP_ne
  obtain ⟨hfin, hcard⟩ := card_Ep_le A B p
  have hqdvd : q ∣ Nat.card (Ep A B p).Point := hord ▸ addOrderOf_dvd_natCard (k • P)
  have hqle : q ≤ Nat.card (Ep A B p).Point := Nat.le_of_dvd Nat.card_pos hqdvd
  have hple : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have hqle2 : q - 1 ≤ 2 * p := by omega
  have hsq : (q - 1) ^ 2 ≤ 4 * p ^ 2 := by nlinarith
  omega

end ECPPSound


/- ### Part 1C: Verified prime certificates -/

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_97 : Nat.Prime 97 := by norm_num

theorem prime_293 : Nat.Prime 293 := by norm_num

theorem prime_1231 : Nat.Prime 1231 := by norm_num

theorem prime_2579 : Nat.Prime 2579 := by norm_num

theorem prime_7547 : Nat.Prime 7547 := by norm_num

theorem prime_16433 : Nat.Prime 16433 := by norm_num

theorem prime_26153 : Nat.Prime 26153 := by norm_num

theorem prime_115151 : Nat.Prime 115151 := by norm_num

set_option maxRecDepth 4096 in
theorem prime_632881 : Nat.Prime 632881 :=
  prime_of_pocklington2 (a := 2) (q₁ := 293) (e₁ := 1) (q₂ := 3) (e₂ := 3)
    (rQ₁ := 86100) (rQ₂ := 562472) (u₁ := 38554) (v₁ := 43799) (u₂ := 23469) (v₂ := 44327)
    (by decide) prime_293 prime_3 (by decide)
    [([true, false, false, true], 512), ([true, false, true, false], 504870), ([true, false, false, false], 319533), ([false, false, true, true], 1), ([false, false, false, false], 1)]
    [([true, false, false, false], 256), ([false, true, true, true], 300674), ([false, false, false, false], 86100)]
    [([true, true, false, false], 4096), ([true, true, true, false], 152912), ([false, false, false, false], 226030), ([false, true, false, false], 562472), ([false, false], 562472)]
    rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_713981 : Nat.Prime 713981 :=
  prime_of_pocklington1 (a := 2) (q := 1231) (e := 1) (rQ := 73897) (u := 571322) (v := 630453)
    (by decide) prime_1231
    [([true, false, true, false], 1024), ([true, true, true, false], 586636), ([false, true, false, false], 643268), ([true, true, true, true], 608040), ([true, true, false, false], 1)]
    [([true, false, false, true], 512), ([false, false, false, true], 256152), ([false, false], 73897)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_966509 : Nat.Prime 966509 :=
  prime_of_pocklington2 (a := 2) (q₁ := 97) (e₁ := 1) (q₂ := 53) (e₂ := 1)
    (rQ₁ := 444113) (rQ₂ := 408833) (u₁ := 708514) (v₁ := 1034077) (u₂ := 371961) (v₂ := 529300)
    (by decide) prime_97 prime_53 (by decide)
    [([true, true, true, false], 16384), ([true, false, true, true], 747291), ([true, true, true, true], 513907), ([false, true, true, false], 171222), ([true, true, false, false], 1)]
    [([true, false, false, true], 512), ([true, false, true, true], 794599), ([true, false, true, true], 651962), ([false, false], 444113)]
    [([true, false, false, false], 256), ([true, true, true, false], 841663), ([false, true, true, true], 740374), ([true, false, false], 408833)]
    rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_1883017 : Nat.Prime 1883017 :=
  prime_of_pocklington1 (a := 2) (q := 26153) (e := 1) (rQ := 1578818) (u := 686806) (v := 1262659)
    (by decide) prime_26153
    [([true, true, true, false], 16384), ([false, true, false, true], 1012992), ([true, true, false, true], 1329997), ([true, true, false, false], 965492), ([false, true, false, false], 1), ([false], 1)]
    [([true, false, false, true], 512), ([false, false, false], 1578818)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_205626529 : Nat.Prime 205626529 :=
  prime_of_pocklington1 (a := 2) (q := 713981) (e := 1) (rQ := 181628998) (u := 59654218) (v := 112346523)
    (by decide) prime_713981
    [([true, true, false, false], 4096), ([false, true, false, false], 60325807), ([false, false, false, true], 95158722), ([true, false, false, true], 66728778), ([true, true, false, false], 26049661), ([true, false, true, false], 120837182), ([false, false, false, false], 1)]
    [([true, false, false, true], 512), ([false, false, false, false], 170779068), ([false], 181628998)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_12416614099 : Nat.Prime 12416614099 :=
  prime_of_pocklington1 (a := 2) (q := 1883017) (e := 1) (rQ := 2323370496) (u := 6360425028) (v := 7550574269)
    (by decide) prime_1883017
    [([true, false, true, true], 2048), ([true, false, false, true], 6284538276), ([false, false, false, false], 9448218681), ([false, true, false, true], 10956876553), ([true, false, false, true], 8385226549), ([true, true, true, true], 7408503489), ([true, false, true, true], 2923340118), ([false, true, false, false], 3192129725), ([true, false], 1)]
    [([true, true, false, false], 4096), ([true, true, true, false], 4562592303), ([false, false, false, true], 8397089731), ([false], 2323370496)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_306477610729 : Nat.Prime 306477610729 :=
  prime_of_pocklington2 (a := 2) (q₁ := 115151) (e₁ := 1) (q₂ := 2579) (e₂ := 1)
    (rQ₁ := 181552661873) (rQ₂ := 298581212398) (u₁ := 221375860412) (v₁ := 352515543459) (u₂ := 243011000148) (v₂ := 479760819743)
    (by decide) prime_115151 prime_2579 (by decide)
    [([true, false, false, false], 256), ([true, true, true, false], 226328941180), ([true, false, true, true], 63634377966), ([false, true, true, false], 46803658739), ([true, true, true, true], 199000264296), ([true, false, true, false], 163376571907), ([false, true, true, false], 203437514796), ([true, true, false, true], 106408610742), ([true, true, false, true], 199473763388), ([false, false, false], 1)]
    [([true, false, true, false], 1024), ([false, false, true, false], 12615483427), ([false, true, true, true], 51862012951), ([false, false, true, false], 76037537968), ([false, true, true, false], 119871252996), ([false, false], 181552661873)]
    [([true, true, true, false], 16384), ([false, false, true, false], 23685298130), ([true, false, true, false], 59768555630), ([true, false, false, true], 3264811709), ([false, true, false, false], 54945719960), ([true, true, true, true], 15339369979), ([false, false, false], 298581212398)]
    rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_7868900052113339 : Nat.Prime 7868900052113339 :=
  prime_of_ecpp (q := 205626529) (k := 38267922) (A := 3532975533601892) (B := 2087667360764743)
    (x := 1) (y := 5680389141219928)
    (Xk := 3721725872374562) (Yk := 1827766234443522) (Zk := 2451179629216761)
    (Xm := 244720864783801) (Ym := 433865173057741) (Zm := 7114871317465293)
    (u6 := 1311483342018890) (v6 := 1) (ud := 1565669128201325) (vd := 35096825803500083995457565702144840555692541066)
    (uk := 3158678759955928) (vk := 983935363312213) (um := 3573540076880460) (vm := 3231109510404961)
    [
      ([false, false], (1217982588954033, 6546048030691466, 2162068704366602)),
      ([true, false], (2265148373777350, 3722347336618407, 908758723702262)),
      ([false, false], (624646150729313, 4887885452423281, 2590260023317566)),
      ([true, true], (3643460142387942, 3650737573822234, 6522665188491219)),
      ([true, true], (1128678170075079, 6381475829155779, 2018739233019666)),
      ([true, true], (4582726990409125, 3504123910316693, 772133013923742)),
      ([false, true], (4235474796891984, 6279623101605281, 3893887334566148)),
      ([true, false], (7659881437429122, 2228573893539350, 2940140137125289)),
      ([false, false], (2722895924823189, 3276087507678036, 4976977660951986)),
      ([false, false], (2942097915004407, 383056397752964, 4188500682984662)),
      ([true, false], (6847895583213206, 6648471886802519, 1964945791051420)),
      ([false, true], (606898667608710, 6385238326724300, 7164142990649873)),
      ([false], (3721725872374562, 1827766234443522, 2451179629216761))]
    [
      ([true, false], (5621401095547268, 2787904556307606, 3305503617087493)),
      ([false, false], (5583010445577945, 5067927309168811, 566021233898963)),
      ([true, false], (1327915197624851, 4494243875631762, 6749448095723103)),
      ([false, false], (1325642213492570, 219565732272263, 2124150822987924)),
      ([false, false], (4335511506200817, 4044981330505714, 5506100594163953)),
      ([true, true], (2251033410212416, 3806284517898309, 5293310035751315)),
      ([false, false], (1851414877474965, 2127066352795441, 6656222555503571)),
      ([true, true], (4861506876668728, 6844901285674932, 3044037564383469)),
      ([true, false], (1726123240368175, 3977866094026473, 6292370465572953)),
      ([false, true], (7229191507943915, 1808479787439542, 7099055609053977)),
      ([false, true], (197600970123453, 1000676887018888, 6133176352968522)),
      ([false, false], (2156279594275502, 4303851904694341, 6687214624509158)),
      ([false, false], (5115352222082920, 6265151625750485, 7491513574710765)),
      ([false], (244720864783801, 433865173057741, 7114871317465293))]
    (by decide) prime_205626529 rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_12559552090856049541 : Nat.Prime 12559552090856049541 :=
  prime_of_ecpp (q := 306477610729) (k := 40980325) (A := 7106982166439879599) (B := 5289458858301156285)
    (x := 1) (y := 7262979696192107266)
    (Xk := 11523809320124995403) (Yk := 5638903637246718613) (Zk := 3667171404343328759)
    (Xm := 9340785001865866270) (Ym := 11964809941495683199) (Zm := 5186993034473209300)
    (u6 := 10466293409046707951) (v6 := 5) (ud := 1899034820246408028) (vd := 217107309182109275552280459589059841585426726522709300807)
    (uk := 1926378342635394746) (vk := 562469069036466993) (um := 10032182103805378399) (vm := 4143209751157494639)
    [
      ([false, false], (9188696149992102201, 7522392091615440357, 6779429330328544320)),
      ([true, true], (9827120052043537230, 7866180757536967532, 8171260445357160631)),
      ([true, false], (2985840622753709183, 11274285979025427304, 9720222517678219529)),
      ([false, false], (6932494187161063777, 2386465257563436734, 3650585888030799390)),
      ([true, false], (11217625049725844711, 12441677525590489829, 7462490792265376656)),
      ([true, false], (9172216216387864353, 3321201737503461904, 4486606786668490428)),
      ([false, true], (6398583294149227761, 3701257536965164516, 1390788683385468618)),
      ([true, true], (7605011837178708900, 6813083339704366926, 3243068695254896176)),
      ([true, false], (1859785158942889926, 1724817715307212366, 3506856879909004892)),
      ([true, true], (1886532280282359140, 9923380189084528723, 2025996847838740267)),
      ([false, false], (1331373606982793677, 2395957244491468950, 12544751564240906436)),
      ([true, false], (12304404616258738632, 11701651911107168414, 5384193142859104168)),
      ([true], (11523809320124995403, 5638903637246718613, 3667171404343328759))]
    [
      ([false, false], (8088006736729554912, 2396078869978462705, 6532632713261779965)),
      ([false, true], (7105146572979438776, 117755025396547206, 822040082986674562)),
      ([true, true], (4479537194007918497, 7044759962274490777, 9795709810828276996)),
      ([false, true], (372286023104062295, 11297730868167935597, 10211949968733313206)),
      ([false, true], (4057770504999586101, 6049155432120313529, 6144158119452321445)),
      ([true, false], (10785114923427360544, 5337650495928088198, 9304482536697035895)),
      ([true, true], (1686751872546911617, 6750855456976060015, 3133013207098772415)),
      ([false, true], (12024219660003236489, 3334187908500083978, 11671025346882847161)),
      ([true, true], (3884491586850208962, 11469127648668260181, 2067254224609956098)),
      ([true, true], (5641142865598370408, 9150499419101521082, 9494467397795734448)),
      ([false, true], (7068899957079200481, 1317154321544408352, 333530788995264112)),
      ([false, false], (1668357193129155795, 8557074218752844169, 4057235625947226059)),
      ([true, true], (1597842680781751939, 8752357835443297550, 5290518546929651155)),
      ([false, true], (6308081361773320245, 10367866446908741356, 3684087699243226570)),
      ([true, false], (1791643208621444973, 346528935070554266, 347727936139241341)),
      ([true, true], (10658679679483292454, 12032253232677753659, 1388565676324490853)),
      ([true, false], (11926770448590524916, 10136792998142309026, 4265723131427655803)),
      ([true, false], (3354500040670359855, 5835743752741057478, 3575639796050967935)),
      ([false, false], (9340785001865866270, 11964809941495683199, 5186993034473209300))]
    (by decide) prime_306477610729 rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_11755740757041262370377 : Nat.Prime 11755740757041262370377 :=
  prime_of_pocklington1 (a := 2) (q := 12559552090856049541) (e := 1) (rQ := 10399648226507545217310) (u := 4279822080612709073164) (v := 8065941988348232119439)
    (by decide) prime_12559552090856049541
    [([true, false, false, true], 512), ([true, true, true, true], 6042430308890615047220), ([false, true, false, true], 5925879418536273214460), ([false, false, false, true], 7579768537696755959014), ([true, true, true, false], 8806372497132052160406), ([true, false, true, true], 5335643511595529374756), ([false, false, true, true], 11716632382824609997517), ([true, true, true, true], 10360709342055022025019), ([false, true, true, true], 3639553101904548469359), ([true, true, false, false], 1379622726441091960287), ([false, true, true, true], 8168710856723489509544), ([true, true, false, false], 1424820573277087114753), ([true, false, false, false], 4954863586275826239484), ([false, true, true, true], 5681933789972169539012), ([false, false, false, false], 9138637126614283855091), ([false, true, true, true], 1479139771742743257123), ([true, false, false, true], 136103727811982481214), ([false, false, true, false], 1), ([false, false], 1)]
    [([true, true, true, false], 16384), ([true, false, true, false], 1464827118036237502692), ([false, false], 10399648226507545217310)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_18145679437533309132469 : Nat.Prime 18145679437533309132469 :=
  prime_of_pocklington2 (a := 2) (q₁ := 12416614099) (e₁ := 1) (q₂ := 16433) (e₂ := 1)
    (rQ₁ := 3919807361600511332974) (rQ₂ := 2184712233619018949472) (u₁ := 12100096078905647075610) (v₁ := 14713943956547609417351) (u₂ := 5502128164008972133678) (v₂ := 6164576034987354602651)
    (by decide) prime_12416614099 prime_16433 (by decide)
    [([true, true, true, true], 32768), ([false, true, false, true], 3851442874982559324790), ([true, true, true, false], 7644096529055655802979), ([true, false, true, true], 12791401567146441557501), ([false, true, true, true], 12171679887340732739118), ([true, false, false, false], 4832663690535088828986), ([true, true, true, false], 1876943213497629087207), ([false, false, true, true], 10929636072948300570961), ([false, false, true, false], 12003993744079446551443), ([false, false, false, false], 5673595243035127323301), ([false, true, true, false], 14045487833880607626109), ([true, false, true, false], 7494209345406053044374), ([true, false, true, true], 15480837713028391023961), ([false, true, true, false], 13055434529646210243363), ([false, true, false, true], 16181097314734031842980), ([false, true, true, true], 4514849992014307835462), ([true, false, true, false], 1354470973687434487533), ([true, true, false, true], 10045542663422012819558), ([false, false], 1)]
    [([true, false, true, false], 1024), ([true, false, true, false], 3367859357509032852843), ([false, false, true, false], 13722064206219578070358), ([false, false, false, true], 1805342508213329099786), ([false, false, true, true], 16995268767489713521206), ([false, true, false, true], 2351351673752983076404), ([false, true, true, true], 5691065441189104541278), ([true, true, true, false], 13074515531659928547646), ([true, true, true, true], 752946192309350053386), ([true, true, true, false], 3808450130615447789236), ([false], 3919807361600511332974)]
    [([true, true, true, true], 32768), ([false, true, false, true], 3851442874982559324790), ([false, false, true, false], 16202732861227628699522), ([true, true, true, true], 15890760592539192799530), ([true, true, false, false], 11170629560487003384127), ([false, false, false, false], 12058193230009474741644), ([false, true, false, true], 2566611652363845270787), ([false, false, true, true], 5382455129509440693974), ([true, true, true, false], 1843012606414113799758), ([false, false, false, false], 14060786260411115071788), ([false, false, true, true], 17039047724470917785734), ([false, false, true, true], 1914419912709722244830), ([false, false, false, false], 8525630484260964432117), ([true, true, true, true], 3499338024636786489560), ([false, true, false, false], 2184712233619018949472)]
    rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_767028866604834801397681553 : Nat.Prime 767028866604834801397681553 :=
  prime_of_pocklington1 (a := 2) (q := 7868900052113339) (e := 1) (rQ := 339442244221398774752458571) (u := 422343391833274093091606380) (v := 609247946534762683847677363)
    (by decide) prime_7868900052113339
    [([true, false, false, true], 512), ([true, true, true, false], 488819374827087862830424387), ([true, false, false, true], 726809396814665395080569510), ([true, true, true, false], 156251724048873623331549821), ([false, false, true, false], 409508626789962970248541490), ([true, false, true, true], 190022418201301172421338311), ([true, false, false, false], 49186565317725523651431190), ([true, false, true, true], 375258107237850990910057203), ([false, true, false, false], 470606181122462269563933814), ([true, true, false, true], 192920643336426590772011243), ([false, true, true, true], 654632088724041385795773406), ([false, true, false, true], 103671062149873724056040594), ([true, true, false, true], 348987166653282434057647717), ([true, false, false, false], 174712563291644431037661377), ([true, false, false, false], 758406737754589882344437903), ([false, true, false, true], 407372354566352790399213596), ([false, true, true, true], 226353052757342563366016993), ([true, false, false, false], 87188763490697188754824795), ([true, false, false, true], 200976593558062932418735394), ([false, false, true, true], 298012373183969587187018102), ([false, true, true, false], 590392385628579847494158905), ([false, true, false, false], 1), ([false, false], 1)]
    [([true, false, true, true], 2048), ([false, true, false, true], 41197192554779435606610333), ([true, false, false, true], 201881550415434006071744919), ([false, false, false, false], 30340579538320134183735512), ([false, false, true, false], 26122163912348702262524755), ([true, true, false, true], 577307439602711350349070808), ([false, false, true, true], 648148884329862061030521117), ([true, true, false, true], 619727572258289420979031389), ([true, false, false, false], 676316685709190556383767948), ([false], 339442244221398774752458571)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_3334584519260772461852183440169 : Nat.Prime 3334584519260772461852183440169 :=
  prime_of_ecpp (q := 11755740757041262370377) (k := 283655840) (A := 1) (B := 0)
    (x := 2) (y := 2572175705164243587962888881610)
    (Xk := 2249763306199701097492644622046) (Yk := 83661866336302678581464810815) (Zk := 2865290924766353960996794466499)
    (Xm := 230105362467577494730779493460) (Ym := 2278041716096148247615634303110) (Zm := 2776122445360857752033570830765)
    (u6 := 555764086543462076975363906695) (v6 := 1) (ud := 2500938389445579346389137580127) (vd := 3)
    (uk := 2842459289391572230354987879220) (vk := 2442425063412997309740184326691) (um := 2994583107568828486616476781907) (vm := 2493063028212952154327033443366)
    [
      ([false, false], (2307361, 3334584519260772461847103659610, 1702914140975082235763805928069)),
      ([false, false], (2325618206728770392308730201624, 1395756251356222238134872902101, 740927783308981971610481534831)),
      ([true, true], (1183185528961930513814587886684, 177248077135393061368223617506, 2837444248902298284810366711271)),
      ([true, false], (2041904331910667664244392648820, 2474476951687944690966992990651, 1834281206524380743349558798341)),
      ([true, false], (1255976996708073428829490746401, 1467314840507827941110612597314, 1040052653836516422478195712189)),
      ([false, false], (2964761787192253936421222943650, 569208639800777900902860369291, 2252233542993485045955566218845)),
      ([false, false], (352880961097283280285029366755, 3011259110909541337330792457099, 1101804553335449251149513616160)),
      ([true, true], (1536341937576613795442144779550, 2102085324492945243657367144240, 2620171125408306909145867772111)),
      ([true, true], (2567326187134526145800591952468, 1189957400284843635695749074770, 3222490902006198299194170937575)),
      ([true, false], (1645319075450185599115440419051, 910574217884241288025194752876, 1164110543788491945563202603861)),
      ([true, false], (2307612363475534799406122817695, 3275171689554627712537150648883, 1335666309572495317759588750028)),
      ([true, false], (511688664298622312556983989089, 531694552821292349427063479743, 3332795783773350850432684428086)),
      ([false, false], (1158928834257249319316019574198, 466628923578088838898082243848, 3115827110946089349379953146912)),
      ([false, false], (2249763306199701097492644622046, 83661866336302678581464810815, 2865290924766353960996794466499))]
    [
      ([false, false], (1685841229360145555298584947655, 3260839749005543877935354807978, 1557170235216711328164884770197)),
      ([true, true], (1212999445327217053117559127266, 2998466835123394170523389494330, 1052751323757647675020353743028)),
      ([true, true], (529847270086506845085461969650, 1342985628074567785990381104517, 226830239290890443831765762313)),
      ([true, false], (2444294021746911833694983021186, 2675572511607972848087729969868, 493590584922509034044267102505)),
      ([true, false], (453076288567185427590425276497, 2225955137197473151910961426956, 690702402676875744483602081580)),
      ([true, false], (1443741119606238119644326023733, 2817347863714229425797814681672, 1385249146397089251832133127935)),
      ([false, false], (1461721475423507003197315199339, 1189629595671107478418757388442, 318920575731868269456779668075)),
      ([true, true], (2187124609640265536914866439804, 183998712750643462617400089410, 2735230325603405524537003465109)),
      ([true, true], (1787488535358358976732070781208, 2754777951285880188223474788781, 247312952896863748083898615451)),
      ([false, true], (944526785466311830903823536875, 2668277285967745132557969906160, 1910236848822761913644980488357)),
      ([false, true], (1639580316826723012204201336273, 814629600434080189916709440207, 698196539865427348145425020456)),
      ([true, false], (1557102053459375241354353301319, 2098185940068468454592977889184, 2492495058228704910454342240049)),
      ([false, true], (1906339985312049005801886132100, 1318224916861036659534104579678, 2308038061595243914353018718877)),
      ([true, true], (2677118395041654839560442002014, 1896337048714054077929210112881, 1731927596061802356473235197270)),
      ([true, true], (2180243868377390053245716639718, 676450925076433026218335923222, 1024100242899145965503359861689)),
      ([true, false], (2619114733733643787447331457014, 2527971103097133253283500502860, 2855794719106468089139036456218)),
      ([true, true], (2651339456473789877289770034215, 1643568332470124731137038353684, 2610777731132997153147053138626)),
      ([true, true], (370837114238570365140890801509, 127924039048423192432687867755, 2028398108040865113255984123067)),
      ([true, false], (630426731517384057413636034649, 1820820564940793275614568681924, 384338375346538510130959909198)),
      ([false, false], (1826738532364269440598042512051, 513855607853238029581630107502, 1510958375173268715808237655627)),
      ([true, true], (193047881857820708478887125424, 1937175366215289126838440112555, 1348676445383788640294299681642)),
      ([true, true], (2192339761671692704811104202210, 2142816740954840099425986447166, 320877990892702271014595666757)),
      ([true, false], (2880378911631779625829105180010, 280868453008917428810851186073, 3037781824859661623682465204304)),
      ([false, true], (2379826996291291706802358881688, 927253032546042449724607755123, 3014951021474798075792835464245)),
      ([false, false], (2618344017300233446894039650623, 2884570907602741833372322322934, 2954325415520294295940298609365)),
      ([false, false], (3197310157322876813079482482261, 1448127188327129209548971662165, 2611496319092855133254442676699)),
      ([true, true], (3196434559141078548599502889298, 1484324130512709752288448264676, 2393176689889097506661163125126)),
      ([true, false], (2787008205347516543247174566001, 1390265996692696342824990599223, 2458328429855102165314685509572)),
      ([false, false], (2097591041060637334927268935994, 639041308663440354114965216876, 1073332187973290198466461025286)),
      ([false, false], (134724549581240908061244324032, 2539944520107434296059579001418, 1840788036717040874233392985497)),
      ([true, true], (1457370761267893265945065367613, 535583666708264311008894417505, 1325424904636494131231152613727)),
      ([true, true], (569628264646538541038392767105, 1095583338208368521639707074988, 711851591353658032145990228956)),
      ([false, false], (2044357664888622870079405992866, 3102417660031283574383492973336, 1104812501503348271566671494371)),
      ([true, false], (1348744147009189675206854376666, 3267374234988180497732429733104, 451478386586296216943630832260)),
      ([false, true], (1516064906208400365639273458079, 1672011940416177974848508918497, 2172337661727432693144994677162)),
      ([false, false], (2496649903554620570877671256711, 2839584957391254979822674510859, 84214018548551455685925849962)),
      ([false], (230105362467577494730779493460, 2278041716096148247615634303110, 2776122445360857752033570830765))]
    (by decide) prime_11755740757041262370377 rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_6630905914959299686190423960669933587531 : Nat.Prime 6630905914959299686190423960669933587531 :=
  prime_of_pocklington1 (a := 2) (q := 3334584519260772461852183440169) (e := 1) (rQ := 1066757320822924832224144261522004607855) (u := 2715670471098428100028359639693293312523) (v := 3152558189479615650061837323334025341334)
    (by decide) prime_3334584519260772461852183440169
    [([true, false, false, true], 512), ([true, false, true, true], 3414418524169802351243638919345735059683), ([true, true, true, false], 2844311521287281951041790039635230029994), ([false, true, false, false], 5410463496558117500020233676277655501893), ([false, true, false, true], 2693114319830676487318001765085066718392), ([false, false, false, false], 943107768801693367956622007539914859), ([false, false, true, true], 4368121231737194490645186417455004910212), ([false, true, false, true], 2239532510672986178256034324299891236955), ([false, true, false, false], 4427079357240864103532771336779882684967), ([false, false, false, true], 1738223772198181791782815162887049967693), ([false, true, false, false], 5036025609977300144234917159507963934050), ([true, true, false, false], 4144960881220014025459117909784848871791), ([true, false, true, true], 1661754751761675114276679377822668708010), ([true, true, true, true], 5961713215624683477723697514368063088251), ([true, false, false, true], 1991177179563753241086549964381804438744), ([true, false, false, true], 4633678038091986827345494810614298423692), ([true, false, false, false], 5210185380815740814297572898644383873578), ([false, false, true, false], 1806154121735148677856201822099465905939), ([false, false, true, true], 4731146534117563082491766956631776061165), ([true, false, false, true], 811832334961867148181562551115415317637), ([true, false, false, false], 3824321193247586022578743341436631972366), ([false, true, true, true], 1945746026554196580015755892112253582288), ([true, false, false, true], 4998595015679682536189417843294590975441), ([false, false, true, false], 203427566941518779615255206906411928441), ([true, false, false, true], 5387723626842668605442678484825873143159), ([true, false, false, false], 5154164728275706077753775197838348023318), ([true, true, false, true], 1523819986693666145090765620256636927004), ([false, false, false, false], 2980738185174341231147356317268691221584), ([true, true, false, false], 1744839395146384564554205081182149545539), ([false, true, true, false], 4630844949308390106752498779925464437258), ([false, true, true, false], 6330163330604437801351368026548223039119), ([false, false, true, false], 2131931350183065436374907906972135764431), ([false, true, false, true], 6630905914959299686190423960669933587530), ([false], 1)]
    [([true, true, true, false], 16384), ([true, true, false, true], 4428060962284020237904728903415354521245), ([false, false, false, false], 5230671723323437340280059512195010334461), ([true, true, false, false], 628913048743805816634871925093327389052), ([true, true, true, true], 2672073191485589921567300616683255236454), ([true, false, true, false], 2483695264897481024029531083958062098877), ([false, true, true, true], 6232036514624992229131658206910872193598), ([false, true, false], 1066757320822924832224144261522004607855)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_924892018830353038829212714882163676655998943 : Nat.Prime 924892018830353038829212714882163676655998943 :=
  prime_of_pocklington1 (a := 2) (q := 6630905914959299686190423960669933587531) (e := 1) (rQ := 140447261072431248732870050550829755606892695) (u := 144531527772853489894492974930904201053217029) (v := 166479016561849761497322238738464283144894904)
    (by decide) prime_6630905914959299686190423960669933587531
    [([true, false, true, false], 1024), ([false, true, false, true], 887462432091974118773718904450318879254822437), ([true, true, true, false], 485178226851734488185177361510213545420784443), ([false, true, false, false], 560196056141054973529246025357899384421605796), ([true, true, true, true], 459572193247409659512228489622991357107806144), ([false, true, false, true], 386375510620213462521817254067987882876108156), ([false, true, true, false], 428289447937087751460093054312377109741199869), ([true, true, true, false], 301604977922265001632192382393264376350787309), ([true, false, true, true], 752910086240060243790239892487214315465941205), ([true, true, false, false], 73185717276172158191490680332695898954411522), ([false, false, false, false], 667433694002732035437083316123085547696576559), ([true, true, true, false], 509091480328237228494486571631524096509873482), ([false, true, false, true], 709067359797408243452581691382117870863237885), ([true, false, false, true], 122215246174636781071168113603826684303151038), ([false, true, false, false], 824655640593862581831437557723293933010950797), ([false, false, false, false], 354410865221817222289812773607138899554021073), ([true, false, true, false], 437893401924390199567344307318841871402649278), ([true, true, true, false], 95619333266447837258199731959735767028035522), ([true, false, true, true], 309527489229663525293295855821836670587410358), ([true, false, false, true], 11210659948875096289190407134563378876900633), ([true, false, false, true], 403153336533792543384617759627946809082547009), ([false, false, true, false], 124493185028491959621363004895000257779434622), ([true, false, false, false], 249011722891757887873312560958013600298103749), ([true, false, true, false], 679840602765785438240716124661078283109501818), ([false, true, true, true], 547745965486942363357774857324112585927265798), ([true, false, true, true], 843754591859596688917104805272799386182168952), ([true, true, false, false], 426090954333091140540091405519821460872154139), ([true, false, false, false], 816033946691131813047538482794408496009574952), ([true, true, true, false], 302071043746280805119228534599274586824419259), ([false, false, true, true], 160647596975324299518643967955607949066143493), ([true, false, true, false], 242065773160355014731724211027864743689387151), ([true, true, false, false], 779946424276844370219298399617826139725784481), ([true, true, true, true], 237659382069822434386432248406265781333851582), ([false, true, false, true], 402224771580273824291308930437954705964255653), ([false, true, false, true], 596804595131885349150476327982796424131622128), ([true, true, true, true], 503787038895239557167440165911979155672348146), ([false, true, true, true], 477760803238275559351236461051471849758141092), ([true, false], 1)]
    [([true, false, false, false], 256), ([true, false, false, false], 87112285931760246646623899502532662132736), ([false, false, true, true], 235014569170206519151440194396057852184191975), ([false, true, true, false], 530514793542090883635599663631794869155202025), ([true, false], 140447261072431248732870050550829755606892695)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_11098704225964236465950552578585964119871987317 : Nat.Prime 11098704225964236465950552578585964119871987317 :=
  prime_of_pocklington1 (a := 2) (q := 924892018830353038829212714882163676655998943) (e := 1) (rQ := 4096) (u := 9640559446093965594477683888163681165905899606) (v := 9640559446093965594477683888163681165905903163)
    (by decide) prime_924892018830353038829212714882163676655998943
    [([true, true, true, true], 32768), ([true, false, false, false], 6788984301531022212388108775541758917389076259), ([true, true, false, true], 10066026089266456674693241469016415817495632862), ([false, true, true, true], 5363121809614882007595524620022723251653521723), ([false, true, true, true], 8288704521924427200270805510430554070247982468), ([false, false, false, false], 8660541138103107803870744502426758070456817826), ([false, false, true, false], 3971040049612549128042610914975388951983337198), ([false, true, true, false], 1017806986505128039514084345808801549423395729), ([false, false, false, true], 10240884177712140508199640766624745426669356801), ([true, false, true, false], 7369913664824882177220442670831147882660407281), ([false, false, false, true], 1903302072091036412189743201347836215508602669), ([false, true, false, true], 905804675282547080580881364708199276481142126), ([true, false, false, false], 9072390656640205881877670833143406500569580833), ([false, true, false, true], 10830504559848105709490322639846137960719468711), ([true, true, true, false], 8394991232627672051600417172012532292430964185), ([false, false, false, true], 11045689522582691440798043857340048148310767002), ([false, false, false, false], 4912826635135120126500715734431957076601262381), ([false, true, true, false], 3441581987609165034504559818056168389122542305), ([false, false, false, true], 7619938192634637931661991358885365352836280400), ([false, true, true, false], 10436024985429861342797198344637402327237674235), ([false, true, false, true], 8785911127858864534995967099675808110314753221), ([true, false, true, true], 6925572003596904051802885776521993832888644249), ([true, true, false, false], 6105904658936511905503151602603907550768799445), ([true, true, true, true], 4331345480786544338023535588302377165865205059), ([true, false, true, true], 9005429406431623104794223097466008909224315187), ([true, false, false, true], 8572721016652638647412682053741199808379613253), ([true, false, true, false], 10180012339169612520186447888664248735772047102), ([true, true, false, true], 1339314257913938445832384238748015782986307518), ([false, true, false, true], 10885134326071489810500149644487386206004961322), ([false, true, false, true], 8379529636182128738844985268778354472878076361), ([true, false, false, false], 6101189451014244640570422500119699598629571813), ([false, false, true, true], 8189832458516469868530869565832521857001415656), ([false, true, true, true], 2933261504266942718749812726093658936516241617), ([false, false, false, false], 3183013281023973492587554475442982580421616724), ([false, false, false, false], 10547718939151075353905593354153051402602249613), ([true, true, true, true], 10068251296017776613192703918808812110329525072), ([false, false, true, true], 10722505055852769742429711074338664972429108211), ([true, false, true, false], 11098704225964236465950552578585964119871987316), ([false], 1)]
    [([true, true, false, false], 4096)]
    rfl rfl (by decide) rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_795773540739262488269167091308872375237002694468164765407 : Nat.Prime 795773540739262488269167091308872375237002694468164765407 :=
  prime_of_ecpp (q := 11098704225964236465950552578585964119871987317) (k := 71699679939) (A := 0) (B := 23)
    (x := 3) (y := 564815288326165865249427275703374236846423106496975255118)
    (Xk := 370419184765247314134400640271114342192384966100069113077) (Yk := 743411339324122377510086990590449751516270863717816476497) (Zk := 741618285883824759714291498292046141576756313416197835867)
    (Xm := 44577245725142295086941883591569734115039196485597889320) (Ym := 347123047278415565136122180724170304752644767536335113835) (Zm := 782518949899344380600874909345680119604095791688135101436)
    (u6 := 663144617282718740224305909424060312697502245390137304506) (v6 := 5) (ud := 237121906419260740045758954044007619478308721393020320771) (vd := 4256)
    (uk := 409430935616462301931596966405639826816112749097549158977) (vk := 381567686175658355379791355416790997737071579588947731494) (um := 97987799297050369172155721932541309921297375165624389049) (vm := 96355691517015534444812937808258419418601373306687735109)
    [
      ([false, false], (742525429281, 795773540739262488269167091308872375236358251456049891728, 28746662514928694337986212539228338259149378054198505212)),
      ([false, false], (51108543815899138725593621420925698742925050563220658964, 723227961711874122282488945575315408768390939091282525221, 273687415575428430560070831256418647290121863739135026830)),
      ([true, false], (77994542482806258596809927986166593296024698341508928008, 108718003909955321638748054553257812307732501542791289102, 162227759676042499710977358439557332006634838039042808314)),
      ([true, true], (503182818064013933926478415163023970945358619732212041281, 588270210788825019743296801320651479016919275287260756517, 443182819763091555711207388694272782881889036198459299380)),
      ([false, false], (678542100340147214979011292514397262045491860096683623025, 421078621607087477966269505875656006771949957259277063852, 586163480935493977444354859499653878545782219682269216274)),
      ([false, true], (127039119687766489123312236921116856744233857648307094131, 257908617775578213201427062979450973808688785390151086940, 660311087603385532576193086512956538466722077416994378377)),
      ([true, false], (8797410146902490082838461669923064348715221398563914265, 755694115868621169846564425274043650993967675417885957182, 484149300258875387942170812167203613428455242881014267067)),
      ([true, false], (418336960559447542236261214823560547642601396998434856777, 383857439156528424052139229603869512895770794490609463899, 214233402768528469325966479500595248888972483481567919947)),
      ([false, false], (658530383157416801768826401647996999445299085580656290301, 375664011211896454386113218616601548669559935368346764238, 504551980863382968344062269538073259576340998993438569878)),
      ([true, false], (669878575957318036629769619560525587442525379325152523147, 717015723872139872438538633678162585850019118370107652356, 299314748815536813269577703022006050142690304122469661493)),
      ([false, true], (86490669118593039129003481817532663259913182215686540032, 476504350652082645355561657780911037624737139653187579357, 335783334523239762573173843906712611890565185682988517656)),
      ([false, false], (756220463598799845905649618578688140371482175820260122102, 624654352259616090481553070549181010619218751452283111309, 765486715274787419844003579935221759840011663939490052869)),
      ([true, false], (572125400589223041657790719226158097677562040067890356520, 484960348534989423817853726054082146460776080544608465881, 318808344860703924491209202556363161768134735432444595153)),
      ([true, false], (423045012051271736459549484710653004711451163167860265091, 245948231878915381486352378496166239109953369873909222830, 454106559205837452766359268008146069300164854115194184308)),
      ([true, true], (261321917850402226723059654751514097630395052920829778915, 283262316632001140408433330724774918961975044161949039609, 452893556234319030027608578870214335450422061192514190425)),
      ([false, false], (653145259986350333980777157039095875268468386891409543861, 442408428069510434142581313312509896985056356503646525267, 764634909806434700973464648566461403717541166940088785060)),
      ([false, false], (668409395462321899387848021971426469537879777854135445540, 768377908263779561802868143123698158555438321581460001114, 384291644667062973387663441114641890110267440716419838547)),
      ([true, true], (370419184765247314134400640271114342192384966100069113077, 743411339324122377510086990590449751516270863717816476497, 741618285883824759714291498292046141576756313416197835867))]
    [
      ([true, true], (562497448868509459719978191970168217164429746920639798179, 788016978006579841015627198962303678991635321187598077023, 135163459285377462393193922122950957972128303717730624594)),
      ([true, true], (781786235089390968473319362923435909972769282916410306397, 102689883162535038840052619943571529505809419695330231301, 684437789516880819581562695285488922111611015080571528314)),
      ([false, false], (787644541568176007907426668935840075565581539672380116805, 367126317296317423084289683356996276262395914767823692082, 590243529644914492875458979928239018534826475200911515596)),
      ([false, true], (66256100566904127817058044922218698257680838807042898769, 589769841402277973744249838261856875878662802796400226735, 648042059726993385343733417991982771142649771382923929933)),
      ([true, false], (748976492709944086164661210612240236522523101058777943434, 353280807303868520154086704069405154434210728803184275893, 172811582529298786992428837323786065790914985460645597600)),
      ([true, false], (274243787974109147026917202672825972810357557200449194639, 641470935392912249170638217253249029626779979138949045647, 723764351867364508398839933349941010531683553037652716405)),
      ([true, true], (738023605965916706089672202369327023328879891774227412344, 200757236220777484546725435082861208076160458328393444705, 35489345602863864860076716581402224842782326186165594680)),
      ([true, false], (478760617722011947519472427265187848597437934148416739074, 509643048247076799571367875714794841894453893592333244084, 1269970390776206303761678006030023257821185140731863936)),
      ([true, true], (449077807551461251902658262543082302183607698858328923155, 508004909844007643229110092778658680759495556347349389255, 739293806336141879511450854191365906779868596866367207636)),
      ([true, false], (15764202436320471553073222102482269013657814761936525305, 741462504182581583408217446681821648526975588676675383783, 466764956070372330509596197790321768714892818817889128082)),
      ([false, false], (655735355846574697342838630298286346478110485677049683955, 722436999176340459046515426611951898223875959616566522908, 389917126270683212338495271915669588411653291033940855022)),
      ([false, false], (285597107733831797259620397333716368721512131669236687577, 738515002299620986386842840193406430807853617054424365362, 679529971148589469744289506718506459278915578108106433210)),
      ([false, true], (690528317176543929123593833339367293232320387423189832673, 171851389565390242956135945198252335900226481326698362912, 24679727275061030684965494208720853804236185476349269948)),
      ([false, false], (248844024228686782431904289726700238762727493508364818849, 657713611537251275063035551898317815649397139310431664335, 681956052326151617350651894792248615524319908209144629458)),
      ([true, true], (409802221433933895071395067566847059331765440709964024757, 162790480310291325959973811519925651706997507312610475624, 274096669048157592517306740660086056182523130257266428592)),
      ([false, false], (415342210642015414218226592574256977820111545803606377509, 672660852784293134618942864124500030058434409368321132688, 623425356276574037516040752689065639178796756275668135043)),
      ([false, false], (241388094231714096582050809522154236392410897485807325697, 609558833995474117494035586655005694031263549739337824740, 561327846450309831827208046018798331499180606734095282188)),
      ([true, true], (597802153574212751391329357223935265970830176319707703772, 698073011985697954220433366573639840149943443700033825958, 92790808331468810693125961678391843853947675443309651358)),
      ([false, true], (321094832961466381146044871672428159820202904371448212384, 340176736157801440869285837447691419717537073705203369264, 466936799052792582062893600459329941475310132804302949094)),
      ([false, false], (480479627850700032241487386258738031413661685179235179928, 331772210120672110213612774205433792954354203054259652005, 188770242819249636007936792219698514916331086830275554319)),
      ([false, false], (38938636176031514889748020983747635025735174438559031155, 789020851682421830590206213045376166605324149472863538020, 307682760533956436423988553976821979544734222386459517996)),
      ([true, false], (194609085463343448306512938379920920279026099637433390660, 623309046881277273862737082054837262037230253933224892207, 253806191813526246345904911422826870738076423653944658172)),
      ([true, false], (533893734485881726750100511065192826077597034461258435605, 395445091193233781344614413394031165469915728766715748434, 447043227278893263695727231333434433864307880030769035801)),
      ([true, true], (411947598591132179235673881125500830117983642176250495512, 760665763660903553246542932092685999454821771781591711018, 253188701914660680986092468187115114053321917082427130666)),
      ([false, false], (169833073818743325491866376676415549651224429111359408558, 665267789386741355877264799288762744564800861365092839507, 504222140240663335109443409816507332766398707809773894790)),
      ([false, false], (243600818676630665640671811282285728269410859250792373555, 278249509809385635345798327505056728924672868227303891389, 742331010224074699570307000945564053748162400769495506568)),
      ([true, false], (658509376590448931192354208752518033424637253534598376989, 771403200819064672024781556661353610129104844938350384576, 253910076237460583967443172837448697567266902125846032482)),
      ([true, true], (783330811973294856336729359571441659637391210147884727904, 397546051774702294854465342671137795856413637447260155151, 651591877140682261209408012373663096949645829066866529829)),
      ([true, true], (769453932884441425286935588010764405188270766593869831000, 648964656441220918974102069255840774555712975557026555065, 524267734806099566922799002003311011498593598433401887989)),
      ([false, false], (698436336649765115946309352525313776081981804043322317641, 326563450313185468950179372552477345763367857824674232996, 5607463460450252770078319554830491060770151761673931107)),
      ([false, false], (486437477038653853291195119303893073229327179800969192502, 222820453241926427705436784234220704792288196007672242239, 425124744435576822742660687758562538923978077204478635527)),
      ([true, false], (774984701927624347860071460906266944189965510376034631098, 778585447117050334399187307499031467831127047608983767040, 253414867867481566008320995073354484727213450982984138724)),
      ([false, false], (210070517173141097598843248038323525424947527503139483293, 365224385471605024563064331780646138348396386599906399070, 223582710886126292050460343590700189066819884313802180817)),
      ([false, false], (382374838355200246506672602971232158834576102059974414429, 420726879179458161236193240723176504188339295215128391065, 121749093926415031059131955407538979472637916835157195292)),
      ([true, true], (146864650739943710756889364265337858601749424479286759530, 511952356044243759207126511674484680338285795529683100152, 344330560382761005858748162055713086645336040610037000444)),
      ([false, false], (122294259997850597400229053363986346949530388714088028338, 728534142236003729698474246651795445304525861854361549303, 33119246973692870876356487339073769185916622656856493581)),
      ([false, false], (420905305332481443286290872944431084885993681635872662522, 269782137772116281522850508667161187301851852095968090755, 301845694089370889952706903882010156602729407923711319093)),
      ([true, false], (791059816388229497273675882597321893942725225239748165420, 561531888501566802569195933537914128744682011242091662841, 179589196517155759094772027004705448797129632364050090419)),
      ([true, true], (300396601129891799047475841640105815257440674269143316305, 760840800387707521593266999206676960673820467619691138125, 454476696004359677450442044908007170373967253069783631844)),
      ([false, false], (467452010622014767377153169677354412467580760372669575577, 485059030260927278623016601806434831481072249352073300791, 25936375271168689347521253388513765542367296805273230527)),
      ([true, false], (574868054814551385142283680239492699745679993759167789814, 476276737863518435127373492257500297369548229832555662466, 149828875301377272220269599109845903723205356504158121398)),
      ([true, true], (103855833831368142799266063538443905511192949165794960123, 606447008117711898740850448806070277218622261103277434712, 772882506510454288642265133432400186129693559141736610501)),
      ([false, true], (379588325939010566782491609367414352688674485336832592911, 115958581273432625810196543710326663902596039980805889777, 558403552617803411133043295557683300348605773567018540546)),
      ([true, true], (210045065789023882049112260801774514289114557846068857838, 125729692807464056574155177651388862357332059854572560582, 628939757764646570386111792959277764984819218320757018834)),
      ([true, false], (480917318008948015087692786532011005737554779398768679433, 777977435979336026250989249529725910477944517901934944693, 459513763997794154428947006377730763205987624726465487574)),
      ([false, true], (270622460232002619577952513295171388542404612518490963348, 732037630591689285777380613513800239031495200059446847406, 412359702435111305629153475452632500298215127726595687333)),
      ([true, true], (421095906621293705483475918319546254837009734533811124285, 506273953120517961539628602936914000545626216760027888899, 28929939617838686796338448720812346597821290183527441633)),
      ([true, true], (293234234638498154347240369512783355744478769723470007872, 380927579932525133161710311740254007914752382447246530170, 513905629941408502741006727470705440144582365500375723055)),
      ([false, true], (313266071617002947640278589254945810575110970138316689866, 777911209240297076741812468316024600344045171781448304841, 551375553939537237375541509499639606260237519201438155117)),
      ([true, true], (417865636685057125765392139341669968285027868544200310713, 339209416289238528326039072767302361307998500367931725013, 705465473068801970034240466398517205893113073321563471473)),
      ([false, false], (506877667218954398255904104621744315761026751239016750823, 35179753303257649982082580275316525342624403268290272280, 138608090941651340513200155596075808248653607435220096755)),
      ([true, true], (264213115218477678502491146360379864508423650590189496921, 261182351893078472756734279953448802665449137440089008412, 235125179241070592283499262544188614775324884933739281603)),
      ([false, true], (330915081692080498910836102650478191557656187580078757654, 306555871175540667846829500476134080776048592826303396242, 562671840738099002626341607575048895746547376332506909629)),
      ([false, true], (655269812671299903853872433646436550859314837441806591076, 125319065911123837939196532916460620274221766866587159783, 220658106066805723543273175577834205646724516995060073511)),
      ([true, false], (707447164680756367704647185118329351962842161291047644136, 751344331356818410170628626886885316998539778955439390549, 10857562604793336113430651089727205060325463709767077130)),
      ([true, false], (694132996127613930623363495890579990367785649552270624911, 93776587967443702082833482831647372051883261851590688590, 612041580416963307862198712619598103693655786634652911243)),
      ([true, false], (126902087820938776674606247587862865591709793681163828164, 337295203404794014394520338732371832208255740745827553636, 184699782760956603318696638900397185325801801707675623646)),
      ([true, false], (263403666593311233235374071784251358238366948213185753600, 239525747977463715690061356665962250143321646022995997307, 16772146813774642945897812158878736871816130221762734922)),
      ([true, false], (158022246183906725497832945442823815279009526627730617013, 34304349265189507306072710182231428634079428037596747860, 663900473583909186895764063552434893460554496257666548965)),
      ([true, true], (253225946668779792743415076380575180532447608206410759992, 792131617212925433769104758412022791317138599133915108510, 420057656853459768782171968924961304843426065213527180217)),
      ([false, false], (287304443898018239550309331804762454388449147876690759203, 332030170530166000684742576772119751914039794853585987038, 94577030907914304289737737710457376632874385301369341753)),
      ([false, false], (175283181551024898935668986655643660788694815489497805498, 598449243607626463883015812427000664725366294123201112153, 764961864297583463352321522608627777591361944931962624164)),
      ([false, true], (539392706144797252785169158383627115207848127011674716937, 136619209919847000334357649540334515017732033454357805999, 347098445390472914266560782010560080327723090317408084997)),
      ([true, false], (24577438773308332272535050048427321716417948546860651086, 616656804962875992477695659109414680579425026643432140592, 579701223246394108993700994135264944122258254002617287821)),
      ([true, true], (90745827234940968468397516675661140062942921527729457947, 259309175096800402039223792840339816524109359814582504943, 554255746217902958875703718308075660531566528440893335608)),
      ([true, false], (147176633380604022260583405538407671385078041956925443531, 335320360111088161673807559795279388238254302098140690087, 158705843384381343093777749166731391631533202120330470771)),
      ([false, false], (384164592884430675388227667275403004121905239694312262922, 673739920252746802415793514357587182731532419420739630800, 241144310910632021147346412235575610110769178792901718610)),
      ([false, false], (202554836294987900986282328342072002813512340546702985601, 691589127992294908407446619090420980982041563115520283962, 366483909307573517044819835493510516200131738667868694091)),
      ([false, false], (304386913092022464481738248932400044675656097923376476501, 96212400088437461667233307712263264612232749633020718207, 262338190773663649886838224457016699106358692516623950062)),
      ([false, true], (157389346230569468207616142776930410465548659894487170069, 246804337911523734366620995694524496633751828733388912579, 235525334480246955137786127784796259864620922399011679741)),
      ([true, true], (754372171689664231958174706095675660750784726857459955699, 771137582571179572448761194882868594734080491327744964992, 554278223325430886158427233382143945355727169822806586469)),
      ([true, false], (705752702254793283558829326405275648686190012147120237123, 429141910962569579601075743574468394156095871978014601061, 588351789798043563334969980310026929775385894527747576755)),
      ([false, true], (20038029943431852952520006916411471120087920593196989134, 58102147853051988383495579446525380350966316528623762687, 578413745736530139477246336265610027571860565526299614940)),
      ([true, true], (132788347520705500795156860080080441547521553064172836763, 395759726922408668723327601918944458272647852389281304769, 511096036080577646955739162176259742162358620912957993608)),
      ([false, true], (737691426244978034502663367256598500015678674907077987920, 745369246099086481533917298418103298494840757451469475102, 297078507388672168204480636312639494451642176693067654209)),
      ([false, false], (44577245725142295086941883591569734115039196485597889320, 347123047278415565136122180724170304752644767536335113835, 782518949899344380600874909345680119604095791688135101436))]
    (by decide) prime_11098704225964236465950552578585964119871987317 rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_43611451909371780812724725437402807704644159510482248385628513846612779 : Nat.Prime 43611451909371780812724725437402807704644159510482248385628513846612779 :=
  prime_of_ecpp (q := 795773540739262488269167091308872375237002694468164765407) (k := 54803847673620) (A := 43368716555516279249759652754077745695156344151425760917804978519080600) (B := 43287804770897778728771295192969391691993739031740265095197133409903207)
    (x := 1) (y := 16271012821298310626104936867944571510006742624839848625854535651205020)
    (Xk := 38538580181229091552045072363434795819984476304155310687665092788283465) (Yk := 7857781288468156450897297730223716543437935603184416951094708815944119) (Zk := 7383509781109261556285475386500332369369792440920188123438864516599929)
    (Xm := 20873215178395631563333848122661289566406805280030181536945979030111935) (Ym := 4768240065735003343385959444089713001345710374562915019913567148911785) (Zm := 20156285518349261516623136028088458090761258715679146127219294362183156)
    (u6 := 36342876591143150677270604531169006420536799592068540321357094872177316) (v6 := 5) (ud := 22815939687799190413972631875527784923095737325609338175050920442677736) (vd := 170697639629716674140073938705043101943436136636932202769247807550459863681333088248421602984046519068249936331414163423890403321337473730460336729351428484498419417626552792332774935538559061830482506690546419813)
    (uk := 12156973925819315037048589616272545180633642740545283254084679460474556) (vk := 2058201044911512378339183657680453767306652443388264322312443240600337) (um := 32203242454459628378441041567844510451353636110952716221162583397441611) (vm := 14883653744837336972740296677923442077388220754328392361914813173823985)
    [
      ([true, false], (15603108406452953392061436518908136487480525654387403481438229931431635, 27240974131435003289290439578982971415885316363858583512828410327247783, 12547247055939040797628386648852486354927929859313196750036347849613988)),
      ([false, false], (31770661500676157109306207625582475585478869118903290812943209559308538, 27425543089306291043043509687080906333607627208562588778405429829968028, 28921717409865361857799856174434286621069638527421888809951564948306006)),
      ([true, true], (37650322100110631557301033385514404700930730920789912665818709160735201, 35362223893068147928894388034164917117221520382059571251010777145489627, 29262169692525649393686777245844729742120869132593993337704659938883698)),
      ([true, false], (2725997787826044434879054577691275409310018929274753893667621238995208, 39774665566036856187132661017011171932175514641476569728504737875474524, 12166375300500335955333450529213166895279426378942747531300126897785228)),
      ([true, true], (11511694225771544110178556803941142311223535726793000053119782697934547, 1830561016363279707082569344420831724043923760268027442645836869672551, 84779320542368773374710712543824715609037564298540504450251954594392)),
      ([false, false], (41331788139934902520601925552299098943392690878988290160828058767714261, 2478272459918400169168076585051736220943728462253936201319475808796831, 15212066160283194947894635431334631205567351889546778200463126830958306)),
      ([false, false], (793477802300797373981248914675689851470253009426995562042474509156111, 33220606018073735315022447570199831025810991979277240565514106903633073, 14791210343142880567251613802359758451137223515975072972295101158724155)),
      ([false, false], (13825031555294177849207215865251451770392478507980666707121900808262981, 3318443690440464910471143002624992421566467767536803069196009080725627, 3278819780881354705898484130226602486432985481184501953829562690895279)),
      ([false, false], (3952491846009823073927000440954760250814864892640605530109184800550024, 25213024925197509549377817584069752628754472991242200721669740463673223, 8038808858228231259621619674778278505686439837195398222465132713782783)),
      ([false, true], (27158877500548847087221540667799026547122776340094138202028746560507717, 18859264611486323899992301211448918946612038742016253217818324404267295, 43157708918596041245325264629751234036895177666716254420301261539713679)),
      ([true, true], (9941765115823591621316025660779965667688802025619367195861222667539717, 13026093524967306548907216564248562918808671752425855475416885765210743, 35527013624181459521048367373966123102144985301591162967841166408421821)),
      ([true, false], (38867655969513661439588349047844844712547496311573915696253213179804459, 13640274679912859023782081314716880171375940216479797617295981751510943, 10355670818197470541896068053484920057528869495290791782659206999121619)),
      ([true, true], (32412312523162673959049124540683361867221459807108680538191710948978882, 27057354558986873148368720283178807581048669639116882769121835936070002, 11875321100791569468349326846390545082889804511636336561152703978909659)),
      ([true, true], (32874765143691336697336836883935447579539283409225682689005959881343801, 28780828085871949466160423545034071609056490847781245165921789789540888, 27559253989451390916994305578614031486357139006173189131251012657593943)),
      ([true, false], (25521036089731187587789274545482297587908288786270153576125838141286606, 1432015281614269576266223121844037548812924379316458939461690012630081, 11706065017180584472009471913015444415821818172477593188220013911441524)),
      ([true, true], (12965622085710317333200207652346327888480594145554739960587224464771558, 3714517395576391059592856286156654539134293829979297110571439529089198, 13905073421861830479642319357342668257655074746711493079264129365825835)),
      ([true, false], (31957813768991490548789099447027498710692032302403990388226122987066378, 26275900572139712455598831750512519186925231512443617097873872718320027, 35764468160525486609212722866055890016113004403433697868029175339880065)),
      ([true, true], (38608020121559937535075708848043858835460613097283336608868827316918630, 4707479304548159283387145939442206772787386628266480867749206151696617, 35899361303991444796703746365370776872001065253331374204639318492239238)),
      ([true, false], (13296911317181857600594495501595935719882954388434309060479894683097537, 3107589746575721876836193015495676052716257265052899591583400344826597, 30811944828168089533299568682107471500473059950436348609734991792506936)),
      ([false, false], (42924228676333114468143935071301760303689947208357502138307935890935510, 37521671355748915439267582264526426626735919511373114889515967551265976, 18649834969589694849209087052260079158461750952311616879953229868205253)),
      ([true, false], (7218536720039462535241936684202171303569809092193179352125223928248951, 25025401674452598541229833145920942416083958757624544528231760262101092, 2571535236050956497474613596456911376913013265316666121538782605651534)),
      ([true, false], (35337284147292310763818763967932783336616636419863145068493590605126075, 2410327984140801777304932814005892355092220972982862897832223776694329, 4164169436080191317857604768005030236543613741942022335092574872448498)),
      ([false], (38538580181229091552045072363434795819984476304155310687665092788283465, 7857781288468156450897297730223716543437935603184416951094708815944119, 7383509781109261556285475386500332369369792440920188123438864516599929))]
    [
      ([false, false], (18488200782071320157728165463144378474050484610436507921113262758662225, 20110032052368989246393155485864703696619126295165004868146030050019209, 29500370484916538623600698515969394093318253190468131928800798054542790)),
      ([false, false], (36369007500842667115228108091817664381824415249169175969528949482098476, 41797445132204866591277777747414532883818766197088836579527996993054624, 6125024069024287087288129216918302329890079350561471374824202092410821)),
      ([false, false], (17397842685360927517790201775779805707704311909368643218249830993435810, 29583068555269461503309514009299473373455966286538060162751482631427575, 7369630781223247244639307523083064975104888018319132825464287262334233)),
      ([true, true], (20463486535223966601255443937348107704128428297627351819972905885860023, 27998442277055839730463684648700568993329717297739904918792744699818499, 5608482256657657081106655233455308853662754611576598042004114276658068)),
      ([true, false], (4462795186749836888894651693134967086457424900152622493262514274505190, 17021224909770732171615452598394326747138798379148212737813214170260601, 26062259139453844166985547434212563106219511855171453851172930830952801)),
      ([true, false], (24719730352063200906691590356643877938536282028199256237806506741013426, 27238029177181832543833614014317813816852550572582196237701064944219187, 14825421181355958988329441196711264705711483673711020269108550056060405)),
      ([false, false], (38413823537473383260072282249321901741480968331489814195396753985646517, 11314450396692166067499666673914679686344164673469724996547836311143676, 16522994524759756701633625377135390417874956006183549490528560068644595)),
      ([true, false], (15723333127295583683394997854348717716701885118530967636261858946295861, 29245424743587721065810393369088597676385341334617681574661652883414320, 10431889905175731682650859676235750011715232863924966532643380355829359)),
      ([false, false], (4530723358479863506639779045895087752185939792248211031507213963805294, 34812693822133355544374708116538295996786742905824324870409499157818084, 42313536363342049560132782446046831929045161671711163288187319074942674)),
      ([false, true], (10649900799720012896941558418284767791342773452592607211361228262783253, 32788899516523789061671010524409790945501266865067790041674482990437734, 37811736850285573987514502484080644267450060356228010315507011503064199)),
      ([true, false], (6880023415146907148748649916877325675024070824389838353830765294839553, 40811915495536461753478101560102996027248004048757948411477220572934494, 15696628079010773630262212250351489372838597475430622916649372138275187)),
      ([true, true], (19762657945402010093526840742236662462463655271264868877871361615261366, 39246557124332188640938475540877121502354878038864021571906726514789515, 19515887429123517179295009625366160835749451763191483434738150425155485)),
      ([false, true], (2107920095156736688153599289209924931586624974276131727314155850973990, 283098688212589904383838693447678353211381046631390038769565601768595, 32656734038833727872065958347537271163794150824398016664931838759352769)),
      ([true, true], (2286523321703650117585211491717602624950118701074006918362044504507046, 27879823405309650439362187773894481833691688213499861603447569011731028, 35100735372229880799150426517683542983490432689586906891344968475158169)),
      ([true, true], (22706978650502575309675134339465737422211036060645868999898237009030170, 19220089376145504135249600852570110423727135243693884941721169386502239, 42178471247904013708676569821585963484631360725808662789179559896895760)),
      ([true, false], (21611865819680894670262450558938986711887612269455544141579315944469457, 33109976165330120702639852844792052873951307802317028182278768670075761, 33226537352644750017113258519530331128159602123082839142986458179410631)),
      ([true, true], (7653390050145869300943648802018882361012447700029586968901605139553229, 21368742223967996740495744768621400367339037103403961630907253323358277, 36020520517009530356750706577391160154846289442287447101197733714291575)),
      ([false, false], (30863638198976041515511845527186513843425201167784340816477852677506281, 14907885374248395274084422650426527996963433479747515897901761530644763, 18724557111664987693670207506089431560359996946397417804507619719244509)),
      ([true, true], (22548174422003042332527523302593813681520657617125450453407462518652350, 21337606176679860788671254482524110064408774010997068438085006834173963, 39791361060372241619682138842083229213693576144671956769332657359800612)),
      ([false, false], (25908741036777522833953180706579775079439926460315017208111412165558493, 40327470716939493070001541495771529016301465341273592972241825421917038, 40985828460921726432897202495616011182925900580359870451769391753576390)),
      ([false, true], (10075638555776985988108538645705406220304272350871742164222182181433104, 14495715605157532975565418817998195700429886262764842327022163772180761, 14884040193299185227235599932915157194288621712543762375714967828163925)),
      ([false, false], (8336789494514686165676765492605937844522055793616045438502780903575679, 24417644469341297374724023712237437644533797070174033238209942480085263, 25172467304422209740867575730211441022429600987033203675231491190443833)),
      ([false, false], (37016263594339919481616220364876463812741064627570781892315318825485632, 5215729847909098824894263189342704649712404155107146382766905816960717, 26191190130586677531337410154471048618247228958340177269296465274782386)),
      ([false, false], (25700484165428428175091196711884598713391310580320589626408578298708335, 41347403110155951822250339237831552092420865081477618415783102009428679, 39076682630192826899313413046503372198684103394455096757765246898175625)),
      ([false, false], (4831340284114384376624079954784283100441553436980552196189006880965602, 23904372990637741997934298145637219514739147231192146727773147615336779, 34844410083918850258584288254103817198228733396155002201238141463652035)),
      ([true, true], (3214968938013207626977204186623560943629175660057073670075493220818879, 10171584255812427714079256932408708903538903441540754235646803709598686, 8433996275181121273777381581225199940680107372733992363449994226882602)),
      ([false, false], (5359059946541766911179790456347711094324126064844114318488203314588595, 5905497091682086630929342849340120103023967461111572456570244536762584, 30841306884043054640115477690797044765594212154789809319880456152302878)),
      ([true, true], (23122491562608325506643419135746559141660290565992843518817262841743237, 13857097760363083800613001732656201230449714408210967480302397452429039, 7760002831163069346345255289294909250261764077358755826413179365360999)),
      ([false, false], (15837322505396884208111369046631764992882252242517469028500079895201677, 35808829446652573995972349243714389683293822592721366251465852329065974, 22086333431601320625872577390948629356384594256480713088779509231475351)),
      ([false, true], (1904351129838829417148500588894719978076351597884932826631209003187484, 5754302443615968570374379356089377612164989245750710065535497683428038, 42082692547806052621026543328690125554272317856179841821845187303045863)),
      ([true, true], (12141499322697137007800541233478562435806507287433259576894962469721737, 12960537449064580237801022679766009610832880705263393714329169541601395, 35285981416707948181361723777889836172016753338889064668914056851613868)),
      ([false, false], (41263472350186889678793597059403899278369508398213234057406957343023613, 34830062575814636295277624369199143985048550502757223862228920832614636, 35406932414596872980575266588286858592635878688294001196403445303721766)),
      ([true, true], (43438209412708278491113250088717093876805139288680134965880338246076284, 12116854905122033567532826216605543714249990831937350361279221276017650, 24695181728184739362204332642585862220451075838466388619214928785016660)),
      ([true, true], (9405781329676900976271901528863508417862427545445889665889949040630154, 19314797498125393308208678875979837633114946309132150679690207861165756, 19127762640787589600239557782711779070950620735022264851678313217710233)),
      ([true, true], (17421093197033718109868476141837532702797875852351205293984977629844038, 19269557927663203700322069819481724172554829435848981621532507298463269, 12275757268338207230707674201634694077701564971956268246955413168144028)),
      ([false, false], (13301167110919065727753287755569605582945702065513796400329771160044392, 34787850764525180966403444826623952307991948950273905059424832940256639, 14554758595992708019674729366228415715130913172840340189510374119548587)),
      ([false, true], (23109568425472638228726546436067495722024598436594639486608759090464989, 10159803389665302679512340025324026520676235813876419367033810636811516, 366095255546119950358792664613725418118258232619794968857198778753171)),
      ([true, false], (13397368960215922627343084159694897189947273272128810573108604403216983, 10451754747543186942630989383757850063811105148917664695785903425241286, 24894842310583663926549604864713443285804942809371230956636708510847941)),
      ([false, false], (25491665971329257468265094276063438920331361571930722799692137642240296, 10162741165810616737787751656525529972353645667131960970912895228727762, 26570472979725786330787695692389385468862471836098971067367087060470129)),
      ([false, true], (34139895759797850035323957715345566272190525610249575438974782380455632, 20822794086374323607820924987684353771099031715540744125522318770143595, 39078004010234264378729143165626806436543630925416250417784117093710687)),
      ([true, false], (1603978435022580953297402614685370339218484474631350586210544007810272, 6159683726718585001976113351987954280314647495469015594612932643208876, 12894866829124289823821115934912104833918493909651763388013120086255307)),
      ([false, true], (19481357657264755712425665469234428780891092988206223297072133706407189, 9884377778211600615825816935360142604498501199067977326806763110023269, 41418301875941279170370610513376784015229316367410026276519832857789443)),
      ([false, false], (24981270841361502161318403644796055553754903477218248339549955355038150, 10237283656673024113567129131062255387396036309114481391552370592196968, 17457242015169537970689609407331226126127969672406332887085474729714648)),
      ([false, true], (3180704609519266771976502494245881688154709826773293229911159972305653, 13890890833216555795865029507251405843031791069558277386545241108848578, 17805808246427301946016007343171017573468525982833411564613027891773622)),
      ([false, false], (28897605299834878263410588500067070221572775285505500186009293455910706, 30587556377478099868066138228512411350492986618088315557857751766850088, 12152859413390145795563520145939664257184363502568339802824404002046604)),
      ([true, false], (19049085544313747305787627022182854050954957383658281973870572259495659, 19201472161355457632366334782556239973004639055144099519843834719645572, 18930720156989305192470857087225081683515160490006632981519050366843795)),
      ([true, true], (37296433239108751834096406654237437934270057949348449237859194780616878, 30791725224606820051286765054237861716907143642164679419452694851187300, 13295131497578464934688554308651305893889370465578765607620954029572887)),
      ([true, false], (9328620534658173391855183372728274198779034516128097844041051687177972, 41373991337585244229945892252254972587690198905305691775383596829068452, 6216122109948268565239091497269238239310644688628550902710208291382066)),
      ([true, true], (41822700864968581400898323147782576604495641423910352613558639160325071, 32223802935756983370602185351710457735853060877429327145300246063745143, 43089623559772682698167653722298249338768240359714097896921812264637401)),
      ([false, true], (26562110522259463688057162686159455061389895363012625887863835318111536, 23898931525917523887642692703419922056066059471539535118007532581590775, 27241585430559030622994934495305842275736347510914702288206942052009079)),
      ([false, true], (29555955458277281188191981147505313410983613829148722456634677598652027, 43334113296430498047860280087950504406715880227686154026613147998297691, 39889228497863581314808975276531536032061699434433346636892429903279419)),
      ([false, false], (13731564000615670922453878076931646343647394561027249426298876624503709, 33632917713104956418005718384276317768129969972776909506820258554975951, 36177353818881292474115501031556655235317478361396496409815866555179090)),
      ([true, true], (26533667619384060839294643729733260640366105538213255638895151465457854, 34957148303619529276007432382443049465443613935081647730715581383848813, 27991545212512994342462053554096713859370892613089622464129820497777678)),
      ([true, true], (8179757522666536035744446782433222664799171357593139179717886596481303, 17765534607509100926647711254009074010844909049666721982201325444029028, 5021297855215269051275397637182309038497958790934376483466821299773050)),
      ([false, true], (31213414248114067353806659187137118498510261809255536878355700841699037, 10163518399401559766064541612602183802753070234513991358349733059510347, 38451214680637360970844456308579851099359123357292403353620999395042623)),
      ([false, true], (30825612218922797029793150688050784744529535781047936696566284188932471, 33377148763598961992119348361222817186956016226308786936879534974683833, 26505052927928724717491461640412238160451281846027065820101973679662067)),
      ([true, true], (35121580313611059675533958995536270118226123132448475684099640129155730, 3280118319702883196910061569909054359000634295537884743873273684557310, 8890238668094948820118548737353469924289918828915513296381673835333090)),
      ([false, false], (40512303293912050331472450950700712436461259915773332890847663199352527, 36359257507807973059224832827258647899363439562445187069186289807138309, 23205568928376138678736650478649916068555906584602768805516944127443772)),
      ([false, false], (41345971506343388972488508580378189290252442745717771096724636968440264, 27206132976158814827874851371362127112380816628110160708048914717161538, 7229430098157921850716887267684165807109966707814778149578395708748042)),
      ([true, true], (30886331989947406043157523486172099103937885464454309143600177532347731, 8574747756216205902855709635866716894485745113044031335603803629958631, 4463319973270773225333178627597163060506264857400533047649460236865833)),
      ([false, true], (15757941139372399139079729848456198188978460997496822619757265008378840, 42288214224576030786387954931408002216343965305850756195594472015108661, 40801814083172713472840702614216221937340556826350235395994639220124639)),
      ([true, true], (8745122763140102763348525857754784802416116276640752214447278943271850, 34804758296302383901401589307766944479020263419429828547098832873387148, 22516831820547873835010345294587809309701236611201191018266309265853890)),
      ([true, true], (39838639186035473908277148809167929552669459899353980158003294020292598, 25886851541866123118195408258816806547627024055804565749233258247993612, 22360214879493617527345341105507965693785743555373297365431204909508392)),
      ([false, false], (10806695226085344449498625143756481718500805636819995264763174639510587, 43088924039065203253962151021107694104652881703752215577764915094699776, 40846182159001866556773598160804795942173280613744645255580753856856266)),
      ([false, true], (29186110140954066089276389943668699168087223301019659739994624849390535, 6728084203208720868484601253645197239106240904520162797944224098781590, 34534252910403973123103226721713769057763235162063105399115566517909827)),
      ([false, false], (3892283020895415717735812096121982173137747469346066726834664646886963, 23600105593653246792326543566847163703716803205817373419160122269174076, 8081601286401170238612757466804060510020106217679335956916247784284369)),
      ([true, false], (40986321133060313260125635805907206470091959158501679438656766179696659, 7230077260755078351073795151338484659781326280029339393083415326935105, 7637378022725426264862313900492223355435651544637545644265958639316155)),
      ([true, true], (12544943215502214618221266362293938729834759757544907392310286664285935, 17654708512209493162051241910057191055224236802276712208782227286347644, 19447733471302700409624265695839416351512577337463327554159149187752125)),
      ([true, false], (6425299318059034287721274794829402138523957800308089959244907575525009, 16196153775471503722116742587143215001564816210672839900466715051234221, 8323384894354901618336932105929410431084506439647920918754054631560303)),
      ([false, false], (37774655165958711142720714818438027727344215927823059182170142577520274, 5666465687072273337363825812000895315324224407359536170114761179788787, 29013868690252760785806290567583028322013397134032278364357365752786422)),
      ([true, true], (39290112494269789481023600338605163658695168784736976031550897215394891, 31237757035272832962741782614008870189253890177273172888996727325412791, 4040876092282833521602245464037615078065279200924008160155587751194119)),
      ([true, false], (20848948031785570690121010815318286176174857842997162758053614108488643, 32009196441281808615615074940839069908078865660842615293856092452360296, 12622793770709820948253833944215024550852253747265341366765711781101905)),
      ([false, true], (15372836303890871899371010524615343283969206372682427464123682558741023, 23652110795976209988408282018114749126617266695997901144970194667962997, 41346737411858934399011844811908488734104727371959726519258752479973184)),
      ([true, false], (36144648523321337287998291731856472585875377438715822471340749666414959, 39637045081323660445125648058366641398946140356381577379955728219945606, 8156250199202099788106928204770981862275715786857678831644996644953448)),
      ([false, false], (295266565749739144866442820171581462085951452384535119617751008428559, 17883583390052498712715062614813621555926477857210112040646315382285021, 3653814834221546993633891729828213770523514798092508713631462000556675)),
      ([false, false], (19437143850076843113897049705292664535977935094708151826301470526822023, 31039760647201843103436979868829783656444209310675609045892991873603068, 14818525682210322893576504034019300101766111566319854338985900103063663)),
      ([true, false], (18447235137210521150569806705862375761324325152399304584051613143665515, 31081696898597396301413604637971307665864138212717870117659482044797255, 6006530251954245585363150372185834742980263448032557197934539340937711)),
      ([true, false], (37017328673127836421399009096258606603006491315170967298888518040682729, 14335406366175713928630693569989552848180128278062153524200322583764720, 26075231120264746567683429325708872775102429706964150990243404071181642)),
      ([false, false], (5412563402535303549881635921685432565705869030704318905607898447523844, 20998159876633501983425734557030591201221481495865822095674049206309127, 39030915816870255464948096889147091288885345780926911122693487558575904)),
      ([false, false], (34299378434811457698248246478071011733885130562832345563390385939666691, 1806898458943931627183414663257498265213852252482183642162239195140347, 13574431898302343839243132249917864459005739613503005959237246739312541)),
      ([true, true], (37400169936414119992398850170562444568717171048944386894029081583708397, 5562434701708627299195694931321561128526112019518250063928013567014943, 9455593103422565487282462076004186020315682252940185659208081071797479)),
      ([true, false], (1017547746667100662877669626900774111716205066009793279352149726861683, 40892610258087459942358830463387785104960055187713678077840216725528401, 41526987290733574007372458746355841854551282269274831920832742925567838)),
      ([true, true], (28486428115933280216602401085514576536858351378498447972485532220752469, 33471918016799475918454834598225080400234165955188103775208283571920618, 2420681096503386469087574347742119812270639973845903192534230082967922)),
      ([true, false], (14170511171701861930245164277273943159042003497668889197654318313997164, 6703923185329527951865122442234659252127571001738414547321747196865759, 10426257112085025384452714158699377347858639308549484946906949768458168)),
      ([false, false], (16131444056590648565879599928373987940349384988093889655295290157842058, 10841690550454668051190757326539362287162435692912489068481614450170439, 26275448211116751958800942965007741366335047372377487270239021353864522)),
      ([true, false], (21964872694504248174251463061061627006253944299816901475672793778242212, 33465337132688557963853868756878877562888625316444662479776361104889948, 36382435323120134749100879955888503702421821007364248281777350641811535)),
      ([true, true], (9794889346309969983189723919917962468077714294427065361754276151724541, 35990373429581430747219076181313866260450376887051986126146803466620866, 29176606563131148783433405839993869571222111241388517943583997649356839)),
      ([true, false], (14569729725608243880716406875368846264416433345630092569327888197601411, 23944722260226679104441738417305602211235314775802588238478461378423911, 26767765085134467298009669633545559781414999845661975487095930054492978)),
      ([false, false], (8351178819350430145692065080122386992659512539108865476286567585382018, 22165228913876821051231400557452894084205734371230220845231917998503660, 17701530956028197415019187739630545251014332801936136847457284679757077)),
      ([true, true], (13815709202821950411814631271677343119649913391113131265735172168597049, 43347908560334408234814085543504008219390020458234748832082259574016731, 33855642751897004194208992675395515585569071288340642282704637444839569)),
      ([false, true], (42344229793272725437631532351378834634441925491343443820155252952770198, 34873032258548784445456956860061745789046387810964562311681301908114249, 16968941107183765291161680834088345319803124080890718484929214250639668)),
      ([true, false], (27749906108281442975123023367771203315866804662918945814419012963083638, 33209523530535113505745790335370275213421491672298718810836456028092109, 22321465500505209500426655371571996810071944452776418092482722391697403)),
      ([true, true], (14915586361667061573245204857412048460010819013844043931359219394072027, 3549420223317265161319155645795062720633834495533590625149659633239051, 30192938774967597715941692023898679629778893621059189002492718221833792)),
      ([true, true], (32526995620160124081335003163307546141079899034815174915886766979428441, 25220076806804548402681181062447026088858244968874295258507645175661622, 20895146284238642954118414000003826015663320966211190297616702745273533)),
      ([false], (20873215178395631563333848122661289566406805280030181536945979030111935, 4768240065735003343385959444089713001345710374562915019913567148911785, 20156285518349261516623136028088458090761258715679146127219294362183156))]
    (by decide) prime_795773540739262488269167091308872375237002694468164765407 rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 4096 in
theorem prime_30580600452196904409276223329355584892025407195996968868775951126238056443210297 : Nat.Prime 30580600452196904409276223329355584892025407195996968868775951126238056443210297 :=
  prime_of_ecpp (q := 43611451909371780812724725437402807704644159510482248385628513846612779) (k := 701205741) (A := 29183403445616185616643772025422134706867345050724102383099680190289302536769578) (B := 9262068813011822274670440240496228173903094301817078632474469751446849543442953)
    (x := 2) (y := 20845056657624419076158303358548407228780092290508817554195050640028916188519368)
    (Xk := 5736246832984976387742854649327696839787994832508842161771611775522440602405045) (Yk := 17997492592386273748863698889013751694376664456589697918053460925935050837705459) (Zk := 12236331510104184276445701174011500381585173473603560480066746319187107883106901)
    (Xm := 7539875778659558371486934301138358960039703062453575086233394756242657405819205) (Ym := 16969032899873292656601500580142222978206388970126820767889180662843574905429940) (Zm := 14985331145842090714400424170308974648995457100489391308812500893720973362111254)
    (u6 := 25483833710164087007730186107796320743354505996664140723979959271865047036008581) (v6 := 5) (ud := 20570236543365030488391223562123707388015474587063822514922781470695135850180929) (vd := 66874582822028820226490103881623372490340458944102968207718858432386684027016954452305699501239612749481753196665722696198011474257531055937010277952679480580709306702126562384462606882564106760357834771695392801490901919290161137398146874)
    (uk := 28534653673147346648940733578587760618564953176162720542628301483000285606882187) (vk := 11417679074563738051692898881568165825174205915477698682884559562932558181399638) (um := 28970010746886157994906756603102179943030127335066145290007334486660583391861968) (vm := 14196098111916104043663862845415562823244162011878830571470217490474016096048343)
    [
      ([false, true], (23882118437384659311107405681789446715345174250150514553811049905364968004873231, 16569177770258564307435926801860454898408213000563173879188963175500910325456998, 24772441474352716142853406834041991639164176543361961229570852133127230187399936)),
      ([false, false], (10834313242523913381638214708476627311349766782148403059536232237198482756379810, 12331473352837998282171047136382256255113048350199434279627938732775926516387163, 27645867171692442355827045796942956091702589676495402341409978396986893030313622)),
      ([true, true], (28337715242333880196927607346974652343655614125518217819910942266400327022396842, 12234209982525725853836527812466835851582449427358637227040968149791700474607236, 842321507131050081418441742070769238001113173946499644997768632700504166339231)),
      ([true, false], (3805491479048492012283604697768493160685691553259035984857304117188715928006320, 20976038054093554594560203261744301004653856653644923861772640122312186922169522, 18463046206674814316890874331067505244001158719575124167756468957272895298864130)),
      ([false, true], (27692851915113171516403186746250312611152076200748031364279528785366802394333056, 15601270487318413395020098430413259186940847765204241277129915936835479362895945, 6557770658949512317587514715397369772822740530744082886682869896567918311836334)),
      ([false, true], (17677387584062201575220194157913939344439904834454756523897428330756152370057415, 23094321426298728918087948625536422831356987689041332714979352985107463264556989, 11838098150498466469569074740359533100218153256269333856124689216894693670347060)),
      ([true, true], (28432174417919293995209484420334887574552233285243114337468709412656617584686394, 12863299859108387695987426622555856713346028459662549453444889567960047374238582, 24219998001931083239157730885509037844404671259400638493789254157019208996006561)),
      ([false, false], (19980286746388955211277948456866752554672060572634709243733474860632686474364626, 27527844326292530540699998220082086078448127217124269652985257760240876532438233, 26125384464938896577656447047124371858110266856466447589130303085712466737811101)),
      ([false, true], (28592072396268613714460962315337489639538706133698441479995689910090343428725992, 29035040292964478646499879537499938090505184918430745259224971580903900765854150, 26215669481454995214100543109611493846455961632208093432319684963030442181587559)),
      ([true, false], (21535380185613545143540564827332737877099218833870673023246132261414244499566322, 23942484194663043617518766794391179845622915605261820969496241590065449629866596, 21363297292256404642937470951507258098694853861518755704220145263966443128950732)),
      ([false, true], (24519177494380635422675448970377030645497901793148907124052199745186242721269455, 4119363663527733536816853639712817147865971979187364054761722289066105324388907, 10022756502601997200743500746769466047026449026524624739906647713507470631095257)),
      ([true, true], (7467556676876365493192712217811799102986004026741281023439467490931402900990172, 18942206651564766079973647434018582315804530851485726783623391516580460470724105, 23996980312282586021464986191581667271245607521421760616135950284791704985792791)),
      ([false, true], (16699749916516104854507394061942877360231656540145066096747917816394535490056451, 17750714857538452418103313166171529973930309600845452981520501549258249796065297, 26281039354110129365498014392665584889257251156115419684431618059096680734354735)),
      ([true, false], (14246862665754361181343323067242324925542769303803537830529607404532874108457859, 21594147240504208830348667965972683425099452076446467262866487592501700556624943, 25328003386767971593717600872871343758891488442293987027097190607689618594773455)),
      ([true], (5736246832984976387742854649327696839787994832508842161771611775522440602405045, 17997492592386273748863698889013751694376664456589697918053460925935050837705459, 12236331510104184276445701174011500381585173473603560480066746319187107883106901))]
    [
      ([true, false], (4349202428702596616689410872255235225918800494759095424084186085345572922308921, 8388631451813473851423646999965795259979425216963068499487189640235550352102085, 7858258828107915375381025867462656418012366627662196611323486385956922742971447)),
      ([false, true], (23591689902054973021133551395447142139310177452305476009983195268856527538000761, 5299087704627967566587990272675020716198930644820089720100245342348891200835756, 14181579354562485531568986318491863322665597544329611594121295889633740039949460)),
      ([false, true], (8443625076706327473942820767538330647450702466645051061532963141499922976023536, 24164707703414217041327372699476104447476371923904729989488785247079841680450307, 9165323373314288713820688444229892452015575817038239570040703248950740827921450)),
      ([false, false], (7951736690862065373799622671052161111230506433752026005082693615521537046524445, 21618053604158076269314017425340191943845440663379680772870275385940545569349355, 3105244117549293093819906423846825483847876435679587798582787495791998480918936)),
      ([false, true], (10557370543483643694335018212598829461064679458040823295139856356854313554245704, 14426339136666456820513869635796934349805130799737208679118523834329565589095708, 12187835072782715791800371455735701344931500587272020438844733282220842017703078)),
      ([true, false], (7159133126585344006082462382769471506497634755393869578814783849857639951032900, 22847952105064935369817231093963205847048144637248271899412836931737750660593082, 29808222421362328028810348987393197171498331748002877850546710302268678743419707)),
      ([true, false], (22478923844729972748378847617792591678926925279406356950662571873170836280425042, 932569486839997067316161211836427728911243574572744931730385809807384532453235, 2838564326036396729569705232110639237879220179538721471785890608926649925021882)),
      ([false, false], (4025427437232383534774933183653735962124879575319349577624683790756205133361184, 16413299171265890963360978400346237223608650163508833693133072114061635091970102, 21968976588301111699774670494843938999756700550793025797765427140620898371076394)),
      ([true, true], (14954264896916426918317010220417205831714854330242086473260723861443327916385101, 3386764990375990193569773304373414194199085021100906455570814232750380744612720, 18707751801611121279086920876840481437076557382016277866990750310546827511600115)),
      ([false, true], (15212526812094474588929647782100073610573019275825252463588972409176667148775867, 12926340184109042227661961596388802848146042608415135438677644391577774625384267, 10538696121147429686554140084697253578838395275245150505381437927219729444035674)),
      ([true, true], (27753743933421582428933468566759826195115654029646704927417979260715229360215374, 17534499635640197929354328630219926276810123135933564968231784979847692653154886, 7151142075492836884594338180210400415551348928464358671449268697300932002244623)),
      ([true, true], (872561903083317340506341437558742257841480152277928759200754863464535047549485, 29562256109589425389703332453393735259298618073972369484492023179824743177668512, 26168793449246874231791735074241838807312749048919135097420938791229218643848458)),
      ([true, true], (18383607601569227530307936659147286657604615326818323890712055626480198578732898, 16256345100898428966747486958990769439418429097584953447273788897903122835814130, 11789085140667476289286761622928010952281972651002204396340271284535367889507680)),
      ([false, false], (8899228541702300122050240533261728983402756112505320282253475207649217040080058, 22812796992892656169807052884729246121570760984950992966873831898719499933751622, 14376735481359896396971836911897869033240869743829596146723709771084342003963411)),
      ([false, false], (19378508584474581500812893449832780820010770686186515869631589400196050437562041, 1895347613818342368161497566991591835085161476772522663477163784724088808159364, 214225713058539752083089224788317934110441229960287590796051451941448422388491)),
      ([false, false], (20794199593334436286617515982748941538880448746953810213526461473422579800861655, 20674666499079917976921764720942163281934296762408467720677110602881339921166930, 19634404154181663084045893095982297235129287537508865678710446081972186683141705)),
      ([false, false], (23667826786602841878155060146973145680222765620258850531441190030979670572457309, 19195821262631867015213720616037354436988718113574601290473455906745158179498999, 28738282260029041801994380893834194161866632243325209313522887984998202173474780)),
      ([false, false], (27560490733283187040185113309140463816068441960201291080719113173216551082695652, 28628568667342298767009364423653093210798894860252651063010812960592321523126811, 24888791704226767937877785260315141635792059723671601446266565357042954862211811)),
      ([true, false], (11046330648851037389815230959204723577694074412725342328339807467756292584705689, 19750955617516748864769980926170789605162787260891495089215857474659226152895854, 16542398581882434348602017662058668774189746033651041917017223552871521883410089)),
      ([true, true], (23522957795569437610700744444290022810286061420170162467530892901898442542970166, 15987545566845076330841694136449453905045456942699907751285926202073336551108240, 2144265996393095164979750058247377074728920795655499489564420839844472780901717)),
      ([false, false], (18683592980454014943830455293483565184608616834355240920238603824940842903176864, 9797888865353890603340582346091783316721202590375323257173356875678917988976203, 17073767643171244010872167413303607338101059509755340109211722208132341707974571)),
      ([false, false], (3167456720015740450321140801290723444330201825910477318020380777537081553787152, 18499965813459812693333587169397768399442928865482078071998459316743692380737909, 20026022919517538635407567366987053929586184635765572438790663677261950421094926)),
      ([true, true], (16601592181048570626624561473197734877646988062997901090072693043662316349657897, 7839701958663734817462618772443620410751174323353971657866764501160870951463708, 17808863863770505842839692902284124595236240308690170648046968321284198339848068)),
      ([false, true], (15939400649109841762209457202044339028046566332272092835483613828431897922468323, 24774077516077890452128754125165488352241022793183907198745202413840098929741059, 29727352638333355427795323690748593181026503865049512320395657188083414361657674)),
      ([true, false], (12029363669325682393666666519624248531695117898032276621127437636586769542090509, 601479235510187296245727351153976628828944878510712768313616183879846759723801, 24140093378318472959376739063909942115949533477018905506946288624359834908252399)),
      ([false, true], (3293077697819874415878692815156004670669900902139496649546015255994054630356277, 21596633577646963189685758190608684934653229952099581686796727534571767510387829, 18476734289968013061284727123006859910172479905439735594160533287214966027080341)),
      ([true, false], (16797023270042953414722446380834511326101897034979025984169688927945904123125513, 165742929617018565983754050017852838181697861610391443023272625197579804395616, 23449507869533880996782270207881583799002197675716242555465563511741438766692867)),
      ([false, true], (20585855155298416788244219827202142381842388759920482449254637352961917999031816, 20349808561757699384014550116009823539178352384813309439788986688960601109876197, 26488437718504734738362797363032173223611609758759155797800539777280682798173534)),
      ([true, true], (23135032917301612954311474478568271397525298933251145570140945641208719237648063, 19736046371002530609918403373425263135685064430483719460728907013600658304384869, 18817330624235971488874634626346936738263758569201061096054143433673128410416911)),
      ([true, true], (29527869870364589305286504274092768500687539374688897101374073995137729514878482, 17224631744954524998819766778301876669656435050426144842432566708061750268535892, 19608310359709088761290804374788546642672393877450215452236974705147559477795987)),
      ([false, false], (28288209386476806532580005325966930709062627486103831795358179264341171933613136, 4134680637586607684513931459507120070688389924705099855621539561337619471233678, 15986973912478968451553003382605810851632458312717709976427240237434849008139313)),
      ([true, true], (6485642733498466676762356346842886573624716387884540913129997689924866940661812, 14654895994994399373068295597846599456268540093172995806016683043684991872437261, 5876260529059790872576315891386911768336624085665766914630851591327545000512216)),
      ([true, false], (20412644062863034561801030513059335200314609807566411068017550187524083495984351, 10325051614191917618267497238556322828153915582961627901580738334318932449531341, 5325505923347054798970029456356061929743537877619978745785574829555275497834884)),
      ([false, false], (8121458667278269327018136676992686268752975821698361369554340038056819773870537, 889088128902711968087562035220940067297650752239642035024951361139932528468705, 21116050844159558360869246745641366212222586104525382572026900988517687973553290)),
      ([false, false], (9361600495518963354284916045905050829874006165326076132358560015419416654036590, 25829143747473518750699970204648943448447322514224843184862478454101498362457012, 10587989837911679747686599519852111073885514791842872573547158024468992024484601)),
      ([false, true], (27862862635509884861915499653756662442373476404616481804852549135428458676189520, 16890222921353689395173352070696625384705087436379354767419263142264246023507351, 4632134901181995841498277044231842350293665209605176455365494383015000907681669)),
      ([false, false], (12536736311733508020103453470904673342094639897118878227046056740434735333121507, 16040983862492264499600722130896446595900016179959086205583788725761582028891425, 19616140811204901455725079111852390767380847115864497807069064806519247840446117)),
      ([false, true], (19463711057635144242986197036382315329873648264725891255894245088866805186673328, 30239803332822258128419743028305863937692212268537469682132985942606683363753742, 4694160317302511268832711212195423418209387805062972145858865373868130276595184)),
      ([true, false], (20898053414838350436865615958785572562750378050338375818418114944093540489366885, 30431991622818091110270410021461539732140817800896860190252523095797006068354559, 6537368815827633713037676054375360814860508154526945767378268014753298033685614)),
      ([true, false], (9097450953712807871688547264868525876982896142243728571374015078417249824407644, 14980124956298737729632631210469351321460718516697846737074430019004781446826285, 10416366716013812340211845757114231471947605255265439419166418199997155298538495)),
      ([false, true], (5376650276032910561145913840932992967187275395706882022615059164838708483633341, 25535689544755683477192713573504890027722156459524203177304343777254812890049668, 7407061091475614958025725143884765670011000861857119597047274080423404416054983)),
      ([false, false], (10878382934888247380281416778568526455561659459534631320711364946464101239896464, 11354118794367509969267929057824422578486053276896859750570701866332912588029835, 11193745124350015459644402556642675883243489621203752847229411987433562732350828)),
      ([true, false], (2568171755875124824787314590062814886167745984763526194855740317968242352257717, 18783729122521562537924706172126681574673181669742444520168647677544382544283894, 29113367683631478766626998330356052900958725928919895649155779781259158678858228)),
      ([false, false], (4514182632869447840213090254683720753399205866320356875934339059168384111196926, 10545185857182282991409289635163337597423622114334496558481710538836697409325532, 5098713544718141940366256729472132204581122037200895631838653843611836274927825)),
      ([true, false], (19598288985565571274908759375868530360672990226956924216039154333458720323675144, 16053901218373960813111991612920818150174490960862293132697914555375846664938359, 3798652338309036389661048072507682412509851668621347297622309690476389697453621)),
      ([true, true], (26459034780969260484673706523369415586627069279523159071213533617388994930705741, 27069954802870306762023079252149615318360566436363847194491581582719926567757514, 24243310733095344707337292459408059981038222798448225652984816266406375061021762)),
      ([true, true], (17583235416955901821271577710486412727134694909072427122851118524009908096602024, 24037834279417750670186707760063868488522275180794375709381265723804682498765435, 15613470249516833536031253423922915887177556050069841156709666750552098767817075)),
      ([true, true], (22947076723872643703072350487392955030687068195414413296793322287530700023036463, 5466626465292257218197974766118474982770114486632197272358077130974636104294164, 23479070057959840224806929268044171250699460144870205876810754708920363724852998)),
      ([false, true], (8546249203487679546238525225312134837879296763312422594908704344149310370955188, 3050519977740951080824432700890106069390125993481912766600829077566529527243348, 1285346594882521788733852803915043747847814083380144685187493677759650261279943)),
      ([false, true], (4818600674678920989042282999726122641265532677076522786782322688555770410445997, 8612519551034483192264925799710231196635752001250902834044389752663573082602129, 18201047049681316110494713985278762697093529343841419615768839531151504758916612)),
      ([true, true], (3866667400318315103472253073493267818687130107273126240250288244959557178516730, 7826243668247809233764933579274332670123664733361521967208580362238984633559592, 23281746892553659829857203973285550801537848949042006778742043904004136568354306)),
      ([false, false], (24024721750685594446581490835806084014190974365390132062093604420154373645559704, 28390940822023989986885501885209607404998776402199421496478375837237304506588502, 10846116266853375508608196017024939694817130099003602980152027705810484639332513)),
      ([false, true], (5538064505043733895867398603413711737160062692588286063885194009080408333194336, 9619216365885871226722878738995701653147872926603771991795925578617417249266503, 12630913656263713938585203290315289191568945850027250300035140659540653874860533)),
      ([true, false], (16678905352854294483966502114087105786826911991988066918736468805547160156577254, 9651613771453042227160260980993613141560835499948203927141687472161148691494589, 5719153010314934581150621077612057532484323628105190753874204476798473636225227)),
      ([false, true], (25007554494427280949338516475070366763485036890303253601975571343771775372868955, 3943521213685455704786917614221529087808072292837334906920886554255407553516776, 464280966008283742818050823847951405642464416492838924356951693987747750360100)),
      ([true, false], (15960298780213015871720805024226861772689175186533954920676047835549451083115685, 762978759977317617035583304743444485226591865450260048487415760698646430745286, 11290935340930935633068370499418461267896089647268727634208343464188768925423203)),
      ([true, false], (18493443505777265067362660877957715694686365585497000927844162216142916766174818, 19512406717035838251144737443237250823830990136860842689257031321553748090717306, 20302694066654209812440471745005307971735172365800112965700251311011696072530147)),
      ([false, false], (17492726017474243145119729650067524485228428463514401282539586033654850901574883, 8025881252713837558153845226326832370668541428346610244688471293061172616626259, 16535586107804107436528155456482786214432671740310727979710723438277915194422080)),
      ([true, true], (26632894965275328871416156999471136265401345796395508510682689980582609012016252, 10354805981536334953147658849225354420882897078490824994972008629782992733101474, 19816837303606007612758932343617673619175489757636708973497919908820353998892821)),
      ([true, false], (26851266081922144209921140068788502645651887238618264945645611976343317360107523, 25979256417684222120552622840799092907828250999554102004688059659202110955576778, 10355931361843867551355399800789389072410302088893198728001815264175439003846854)),
      ([false, false], (25167814885512844704362228009367662309361102509141002743912418832231091922497447, 1256044459118786080143892443547136062552071044626754061420648945144312160820732, 5613167632536062847281085499036286693426315649733597108217700124036332948656324)),
      ([false, true], (11518687015292727722020648535058135129018770097487596106570195554390585172339001, 25680685283805132954726361134075132836582952454671349360794582107073134049447900, 10416177747717669755013805183771189333176164995254446090754063519632490772725435)),
      ([false, false], (9780498682435146237050447237406278503854751702617069134099497505781439239105464, 18442197005765871791102468057033223734671579138744776666140037054585757399213555, 29479188154029923006863254277885233924857300501524435577356984085770581307025423)),
      ([false, true], (27004100043833216773372593284682909612299000246364659217898974098832974055697307, 4235122125849865352659737301256862775661511715553459183802797274527027652541786, 30351708278761722532262519891778036251624574013679777063631006836655744785103443)),
      ([false, false], (22555283037927659936571061697480141086875022503610558659126097085958952178308889, 24308491679277720817564282231818222883687385313193261280018765466385993102494865, 7041721032331247669814904721190900811107301322070870228443862429153582127895293)),
      ([false, false], (28465936487099353899833327748823412556683003998643409786801412027551519144723943, 8246372863235161876437059795192264202134097626387985225885162073022172087599189, 14351822540550782830393242629089217648879922080225255766571640702498802503224053)),
      ([true, true], (2393870489348194062629284776302834946743463200168639794785366738773828523879133, 15632495154444268043008227614273494497747644071325110273801422970225701873574625, 27265148297306106211520588058606038353464237718728405376210444668205741886203953)),
      ([true, false], (13246252904433002192950722679154685540660020266166860619177347414316761229308904, 12164215461277367205109523860229148548875746324108759070384988401625101896068508, 3030801561117750565496826370630490394897365189318796718657421673577484094749381)),
      ([true, false], (27645454986270226773618872218894805585930543065630777831859955621019066359960879, 12606085507134409843733893052946101925522548593932070213957873588013074887288696, 8698622809337086493827416571902524385147430901702929593160501900958308976161803)),
      ([true, false], (21948583591279024852115333032571230503549649449776892868594291044628802810329446, 29593101560246753700328224698556645428987017047489439560424708459209850706083387, 9127438303103895324577272179287978626089752512930774888019536005952622184991984)),
      ([true, false], (27657047800022543247430971757764729857260308042367910872607745312790251202764274, 6635284727487462161819789619048419787156413400237830188648185650428291629232340, 24500524091017936904990274634070001260895768715651758749486324050656931548983045)),
      ([false, false], (27337491930641331144617958281895732690947935518305414325937862157230642631028438, 3882749244491468026429635705699607398373286041719826310973844602213717356265340, 14463597284856210384060544132080307274207844406305366646112711567631571192404722)),
      ([false, false], (13242227483416729759567684700603405382785187450925340571712267789910446219427322, 26301383874958368509535433512740890221847752527966223149650322122282781859832867, 8651753262868231788918270623551811485840906656549348989116989991588702373386145)),
      ([false, false], (737144005190081050773614924969862337079794455509400982630000484646764485681266, 7330808247237458767536831658095863373020916908039279840184698351300996331146448, 22529557759768390492691171157854521523246659320849727002932416725205332442192952)),
      ([false, true], (9548561226303477078818910705434955526812024588388069714278469229811674873897022, 12413647128544431460223888244550632319692855642490151705137750188117204517343854, 27758193431587431446391463422288226339283589071901756019055177528703262796976910)),
      ([true, false], (3184794872959770736420125648583535331432791201367025642262027673538105353587267, 19117322302040683315822913686513677856872704964212935985934948224695487910791360, 10008837230078451308426296458628808657937953898476630584520335981146844293699371)),
      ([false, true], (2094645651387858922749005495633788562154776835965448710614019700998062520156885, 17825486865710778528270202929267072747691221429243844688007581907511682341046929, 20960850418725613303809336116117506880272555775331487147571433548376924521268534)),
      ([false, false], (21541608637969466974558814736432290878753052020810902387762254898236171455451869, 19054819786164788005044841185135731836866129216588265025405576558456471345743064, 16184428767089170800326363715315861241463150412823687718302142284104234709197312)),
      ([true, false], (10967780313331526721386920399744955583042427391851520289708577881411359143495054, 3200552255177783817503511596973358713707223640486057070952262626171870476152716, 9895636681595821167820307349088382234324800728765934370752481428452211643979522)),
      ([true, true], (17057564801086123771594881359835422917283665237174616787955718917295672701691374, 17570492596830015608282512390870769161702317584124512789730616816691599503472766, 21471118392622016086539129879360365763805637896052672374621750535816741710728841)),
      ([true, true], (13120879816981396980785188196881073772329827173165508503530848410700824737565641, 13571265184697744963879235967955342066526817045798513664336278688547056869055916, 27170606660441711128598299514141380490582793844916966946435487787608462695044050)),
      ([false, false], (8993516549458219540197066249042571797640127198215466154343874576413317297672332, 17896782708181043463715498893582464365665115029412838379541466311190952040690157, 4923786740296686864291669012193801910600168483820850670782419773584661386092832)),
      ([false, true], (24716173293751043550073250098717141886731850119621990544344759758155609849564179, 28676624851303039481537233712325008522770610858696519469733470177498946006041999, 30342730385853114808649377866952065949538475719338309633491386487838529216520565)),
      ([true, false], (20200210603058183996074742501869605333537420575093780847690915003333212131803429, 16016844975885803926326764329262764059509628060940282032766537398160983357873417, 25862978087968424696468934740751348363911187099374555411174839368129113268426780)),
      ([false, false], (28404514554195393670162865065934880807995712147945078599649164695550346416065603, 29507722688380560486628654986285479552941026614773716975824848873840539553786046, 17014617737026678026191901778723354085137398692210595296424609652922743205824350)),
      ([false, true], (728478144437931367128049122166377458421017634694726452791759114078940725210275, 7043669875040680067826458075482199482197785015060092978369882973161234122662409, 4358340839753908581624238807825222863130750008252170030185327075252444560208857)),
      ([true, true], (18129845441990637634710163004782078356778288106046474417272025194464714774105647, 19888095660333176556438180407340262416742029852120499367997632438199452042155, 2397434193323436230975547178545315700685912335670505039117306679065253306623151)),
      ([true, true], (18855576284977948310612852422209039802259322000152098827158446547807986498232030, 2046341488701196529587888341121925485352490170302442658056993358002357139234401, 17306780356942999800907430499710450283842272600375747309484106651090440222738783)),
      ([false, false], (11279066776642812740051226203446065307093239190835998534114316167137167678771447, 29032659186646205609845795042887285848516087141075597010146815231818492072730368, 17112936272193217842010717857804704833713701516611835838615556521347815667717787)),
      ([false, true], (20827650974463014672306105518221480461314216765253728016100447740684448775259975, 2790348744197182069167776582575854857717773236195957462347052635213428288971618, 5854922856640024273469378446519019725607078525045516260324001705642441108973729)),
      ([false, true], (2521827643800302927573403372917495481112158127289566059492785787779365618949590, 3876717423294756389933229184699991790639495060427617403490730880238013474275605, 5186629868242227293299615215176201795432653781710255021960464089081479248281334)),
      ([true, false], (26344186695453370706971971943145838499922274354469696000215365540930151180216659, 3979196180686019260309865741745927435325543451298772436430576552294544571698891, 25887368188714791521314443748675418163591162888738216913594496487038308084142268)),
      ([true, false], (17973594783108854787001100650802836124197032399680086453839388250020610443413891, 2032774489397577933829931682398848784060485769584232809479991662391248436353479, 27168338625418618263411624524833377475593039260139818527784097914158811679152485)),
      ([true, false], (30208059706451856280590142043488257763141013227393790787719244246851905623709491, 7531561543882044915511887131092236217793362097521383114564949685821436087563983, 20487527907563881522706372654910362284079400631578132988096562737325119541695083)),
      ([false, false], (21431791423544636440235904923535509788989345641604206392605951723569412171975760, 24760070564843336144622189249815079453038837691597388729913113544018165569834383, 7289894248882581878213160054197916748472384662827544365850961244659927315553943)),
      ([true, true], (16804096976059686607123929497822997275009722656634615680798160761792537824965010, 8409710813430298993926057418853608870042130772723919053142816737344619327504993, 17361655736252169078219603462571151394741860644787847123345775386338881780896956)),
      ([false, false], (22934740737226489397725800464276937984963621740527287263906332380909978644445380, 11655994080691373613426939889091333862579803645980708691313783741617492598374375, 1437702940498270411305941902815727012440048114574709753541611475525598150870046)),
      ([false, false], (19388945495180771892854828394056338722479450393496689363895941642091638738897904, 27399846224035401353958096176511308579159629350582184573351025979285485304082238, 9566251487838544395497338563684118675308763562581995731809236076255490702070502)),
      ([true, false], (10240231275516658528452881338649287935584768683742715186890481269400935594423015, 9229892759869733877089531581472018816325193310243986561822921394037629426469131, 28394299347478452587181505955705306613496934143146207239247289898747184803374768)),
      ([false, false], (15455388460376643491771199804572053283767392633447040471136197746021518260242306, 16564110185013230949435932092764027242100534736952701659851658712987920009660587, 24468116789376119050281233155173114864922682246152884213004989201146905345948838)),
      ([true, false], (18708402198077902968828089538832245098585386081110412460404175263071874202222904, 11402851444342881738875252667154648186611290967005446207531708927951177235491191, 14038500422673238113136958130144249858750275109986693199438396213658461246360515)),
      ([false, false], (20114884241170885226835628223821698437803550985898862767157166647655477008321701, 3733788563119764810263256449196220877266636070116014138524055775418787562536152, 26376874714800493749455765218706007569141376672355873846983680557077678331769948)),
      ([true, true], (2273353624496108818210420338432201511193823185608839344388680231707949656022398, 26863775002318959356149321591598231307945855430776321657025217160342512587480222, 22186200813601411520595403288733798052399967537910849233888429861804004232412360)),
      ([true, true], (3419090972322671102605206707157253379596663692736788059299578065306119587389623, 19278073985643448358301735247156749713646459803053442956436982535027602962468174, 29055453203217304672767767470241619764201308758949196246139134986039372351738855)),
      ([true, true], (19332385498196291038097953753163061738026394798617878450979082495024621314068955, 11548156744112940114180164193376440132281543180061834062880807017497703668714580, 19084320999288793038732371976252722113122946245278804710823295325367648913696342)),
      ([false, false], (2973413458705501705143681251058759530137534492961763394953533827723045665305620, 17332185161546835922561072906058172368757446958003912212052160965280200245290034, 17752585007725810032569892073373925769882115219935041250845384385088019022977185)),
      ([true, true], (474666708325519721016382472516505188818872641989370170429825723298269191507915, 5745086095912935655683182343346634014341413459548895950727573205785843876690111, 13886506369879172494097915295324469241882485690874429105643028514254055151847827)),
      ([false, true], (14722004179466416954185435681104167293839930472468943346124045076706416378190787, 9371765769017244249209379111478313430398140050050032898049874268343290383883060, 23802870348512374316878479484126960858840736940722728872327959104259461688751594)),
      ([true, false], (11854259230853391208791019634536240102834112887568133370412366690903425894997727, 14085783958823183602414280808100252909025408983187029903640416313112198782125744, 30193289699928233930610725837495415354442705829655811365882242503046589910005626)),
      ([true, true], (13666235598420930727667780426660632346379188596324921216747597833944587110060775, 21262735130125211216513434417590748923071606838538054456704026893598840020831011, 23137619141372653722857491685143584390786804462039372325515152763127732755764733)),
      ([false, true], (19545606082382166904058743095688238522797448115928366785862365420511628432253755, 28122672657782177645608600392602035824774888967891221697473078685241759185384566, 10922629589444287624878477898821997329628136178827306775946884028562839981084477)),
      ([false, false], (2602766532396236844658811182615206651098940430135896308872133014803015195466143, 21190898097017869966533018309202085897162939947676045811325684915484214870844790, 17367802308428848612455630002711019993423148235152428694576903303126180200821739)),
      ([true, true], (5290229230306620893189836808343254048889425149977008125279176796842526077850659, 1906669678286640007669454238825345300808575825317974465146349370518274549512306, 13674726139256810314887423341591301689965861340406392004287172217298386353127349)),
      ([false, false], (937093812686069660555867750807606688672759714571449096916527186511916532248124, 2487776626409639775715172909345539640362791158758579874336081318107404050527934, 25329530765991061221391508849137110231506801287113285367960605390450434105991598)),
      ([true, false], (10929717602700116932904389593226029845162780221834664310752009354684746053430071, 1299006743991464920186640086819157292423577261648800228555529947257374576497977, 20700628257497529994707796496728439078492200263111381694255559960824503567263510)),
      ([true, false], (21563881704914068524101827401106544231056620375532891068227488194542851387120096, 215722065331147084752655410020945167330176890312857189285208206897665470673560, 22087976918192708668902152647867307171682115404545099010465434547138414645728596)),
      ([true, false], (7539875778659558371486934301138358960039703062453575086233394756242657405819205, 16969032899873292656601500580142222978206388970126820767889180662843574905429940, 14985331145842090714400424170308974648995457100489391308812500893720973362111254))]
    (by decide) prime_43611451909371780812724725437402807704644159510482248385628513846612779 rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl


end PrimalityCert


/- Local 2-descent analysis for `claudeAlpogeHowell31`. -/

namespace LocalDescent

open Polynomial NumberField IsDedekindDomain
open EllipticCurveRank.WeierstrassCurve (claudeAlpogeHowell31 Δ_claudeAlpogeHowell31)

/- Part 2: Integral Weierstrass model `W`, cubic field `K`, norm & discriminant identities -/

def E : WeierstrassCurve.Affine ℚ := claudeAlpogeHowell31

def a4Z : ℤ := 16 * (-1284727764113567728281797636015784768866707681415849262157224232063) + 8
def a6Z : ℤ := 64 * 560368321454261339256859338901915312332769858684945406858043869199456710681989058863306170127006181 + 16
def c4Z : ℤ := 61666932677451250957526286528757668905601968707960764583546763139025
def c6Z : ℤ := -484158229736481797117926468811255292357508238788175012972498868670847390044003856563630907590456883225

def p4N : ℕ := 18145679437533309132469
def p5N : ℕ := 767028866604834801397681553
def p6N : ℕ := 30580600452196904409276223329355584892025407195996968868775951126238056443210297

def ΔEZ : ℤ :=
  2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 * 37 ^ 2 * 41 ^ 2 *
  73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ)

noncomputable def VC : WeierstrassCurve.VariableChange ℚ :=
  ⟨Units.mk0 (1 / 2 : ℚ) (by norm_num), 0, -1 / 2, -1 / 2⟩

noncomputable def W : WeierstrassCurve.Affine ℚ := (VC • E).toAffine

lemma W_coeffs :
    W.a₁ = 0 ∧ W.a₂ = 5 ∧ W.a₃ = 0 ∧ W.a₄ = (a4Z : ℚ) ∧ W.a₆ = (a6Z : ℚ) := by
  simp only [W, VC, E, a4Z, a6Z, claudeAlpogeHowell31,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, WeierstrassCurve.toAffine]
  norm_num

lemma c4_eq : E.c₄ = (c4Z : ℚ) := by
  simp only [E, c4Z, claudeAlpogeHowell31, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  norm_num

lemma c6_eq : E.c₆ = (c6Z : ℚ) := by
  simp only [E, c6Z, claudeAlpogeHowell31, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

lemma ΔE_eq : E.Δ = (ΔEZ : ℚ) := by
  simp only [E, ΔEZ, p4N, p5N, p6N]
  rw [Δ_claudeAlpogeHowell31]
  push_cast; norm_num

lemma c4_c6_Δ_rel : c4Z ^ 3 - c6Z ^ 2 = 1728 * ΔEZ := by
  norm_num [c4Z, c6Z, ΔEZ, p4N, p5N, p6N]

lemma W_isElliptic : W.IsElliptic := by
  refine ⟨?_⟩
  have hΔ : W.Δ = (VC.u⁻¹ : ℚ) ^ 12 * claudeAlpogeHowell31.Δ := by
    change (VC • E).Δ = _
    rw [WeierstrassCurve.variableChange_Δ]
    simp [E, Units.val_inv_eq_inv_val]
  rw [hΔ]
  exact ((VC.u⁻¹.isUnit.pow 12).mul claudeAlpogeHowell31.isUnit_Δ)

noncomputable def hZ : ℤ[X] := X ^ 3 + C 5 * X ^ 2 + C a4Z * X + C a6Z

noncomputable abbrev fW : ℚ[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

lemma fW_eq_map : fW = hZ.map (algebraMap ℤ ℚ) := by
  obtain ⟨_, ha₂, _, ha₄, ha₆⟩ := W_coeffs
  simp only [fW, hZ, ha₂, ha₄, ha₆, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, eq_intCast]
  simp [C_ofNat]

lemma hZ_monic : hZ.Monic := by
  simp only [hZ]; monicity!

lemma fW_monic : fW.Monic := by
  simp only [fW]; monicity!

lemma fW_natDegree : fW.natDegree = 3 := by
  simp only [fW]; compute_degree!

lemma hZ_eval_mod_31_ne_zero (t : ZMod 31) :
    (hZ.map (Int.castRingHom (ZMod 31))).eval t ≠ 0 := by
  have h : ∀ t : ZMod 31, t ^ 3 + 5 * t ^ 2 + (a4Z : ZMod 31) * t + (a6Z : ZMod 31) ≠ 0 := by
    decide
  simpa [hZ] using h t

lemma irreducible_of_natDegree_three_no_roots {F : Type*} [Field F] {p : F[X]}
    (hdeg : p.natDegree = 3) (hno : ∀ r : F, p.eval r ≠ 0) : Irreducible p := by
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g h hgh
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg; omega
  have hg0 : g ≠ 0 := fun h0 => hp0 (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 => hp0 (by rw [hgh, h0, mul_zero])
  have hsum : g.natDegree + h.natDegree = 3 := by rw [← natDegree_mul hg0 hh0, ← hgh, hdeg]
  by_contra hnu
  push Not at hnu
  have hg1 : 1 ≤ g.natDegree := by
    by_contra h0
    have : g.natDegree = 0 := by omega
    exact hnu.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg0, this]; rfl))
  have hh1 : 1 ≤ h.natDegree := by
    by_contra h0
    have : h.natDegree = 0 := by omega
    exact hnu.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hh0, this]; rfl))
  have hlin : g.natDegree = 1 ∨ h.natDegree = 1 := by omega
  rcases hlin with hg_eq | hh_eq
  · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hg0, hg_eq]; rfl)
    exact hno r (by rw [hgh, eval_mul, hr, zero_mul])
  · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hh0, hh_eq]; rfl)
    exact hno r (by rw [hgh, eval_mul, hr, mul_zero])

lemma fW_irreducible : Irreducible fW := by
  rw [fW_eq_map]
  have hprim : hZ.IsPrimitive := hZ_monic.isPrimitive
  rw [← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim]
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have hred : Irreducible (hZ.map (Int.castRingHom (ZMod 31))) := by
    have hdeg : (hZ.map (Int.castRingHom (ZMod 31))).natDegree = 3 := by
      rw [hZ_monic.natDegree_map]; simp only [hZ]; compute_degree!
    exact irreducible_of_natDegree_three_no_roots hdeg hZ_eval_mod_31_ne_zero
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 31)) hZ hZ_monic hred

abbrev K : Type := AdjoinRoot fW

instance : Fact (Irreducible fW) := ⟨fW_irreducible⟩

noncomputable instance : Field K := AdjoinRoot.instField

instance : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := (AdjoinRoot.powerBasis fW_monic.ne_zero).finite

lemma finrank_K : Module.finrank ℚ K = 3 := by
  rw [(AdjoinRoot.powerBasis fW_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, fW_natDegree]

lemma finrank_OK : Module.finrank ℤ (𝓞 K) = 3 := by
  rw [NumberField.RingOfIntegers.rank, finrank_K]

noncomputable def tK : K := AdjoinRoot.root fW

lemma tK_cubic : tK ^ 3 + algebraMap ℚ K W.a₂ * tK ^ 2 +
    algebraMap ℚ K W.a₄ * tK + algebraMap ℚ K W.a₆ = 0 := by
  have h : aeval tK fW = 0 := AdjoinRoot.aeval_eq fW ▸ by simp
  simpa [fW] using h

lemma tK_isIntegral : IsIntegral ℤ tK := by
  refine ⟨hZ, hZ_monic, ?_⟩
  have h := tK_cubic
  obtain ⟨_, ha₂, _, ha₄, ha₆⟩ := W_coeffs
  rw [ha₂, ha₄, ha₆] at h
  simp only [hZ, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simpa [map_ofNat, map_intCast] using h

noncomputable def tO : 𝓞 K := ⟨tK, tK_isIntegral⟩

lemma coe_tO : algebraMap (𝓞 K) K tO = tK := rfl

lemma tO_cubic : tO ^ 3 + 5 * tO ^ 2 + (a4Z : 𝓞 K) * tO + (a6Z : 𝓞 K) = 0 := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  have h := tK_cubic
  obtain ⟨_, ha₂, _, ha₄, ha₆⟩ := W_coeffs
  rw [ha₂, ha₄, ha₆] at h
  simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero, coe_tO]
  simpa [map_ofNat, map_intCast] using h

noncomputable def xK : K := 9 * tK + 15

noncomputable def xO : 𝓞 K := 9 * tO + 15

lemma xK_eq :
    xK ^ 3 = 27 * algebraMap ℚ K E.c₄ * xK + 54 * algebraMap ℚ K E.c₆ := by
  obtain ⟨_, ha₂, _, ha₄, ha₆⟩ := W_coeffs
  have hcub := tK_cubic
  rw [ha₂, ha₄, ha₆] at hcub
  rw [c4_eq, c6_eq]
  have h729 : (9 * tK + 15) ^ 3 - 27 * (c4Z : K) * (9 * tK + 15) - 54 * (c6Z : K) =
      729 * (tK ^ 3 + 5 * tK ^ 2 + (a4Z : K) * tK + (a6Z : K)) := by
    simp only [a4Z, a6Z, c4Z, c6Z]
    push_cast; ring
  have hcub' : tK ^ 3 + 5 * tK ^ 2 + (a4Z : K) * tK + (a6Z : K) = 0 := by
    simpa [map_ofNat, map_intCast] using hcub
  have h0 : xK ^ 3 - 27 * (c4Z : K) * xK - 54 * (c6Z : K) = 0 := by
    simpa [xK, hcub'] using h729
  simp only [map_intCast]
  linear_combination h0

lemma xO_eq : xO ^ 3 = 27 * (c4Z : 𝓞 K) * xO + 54 * (c6Z : 𝓞 K) := by
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  have h := xK_eq
  rw [c4_eq, c6_eq] at h
  have hcoe : algebraMap (𝓞 K) K xO = xK := by
    simp [xO, xK, map_add, map_mul, map_ofNat, coe_tO]
  simp only [map_pow, map_add, map_mul, map_ofNat, map_intCast, hcoe]
  simpa [map_intCast] using h

lemma adjoin_xK_eq_top : Algebra.adjoin ℚ ({xK} : Set K) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have ht : tK ∈ Algebra.adjoin ℚ ({xK} : Set K) := by
    have hx : xK ∈ Algebra.adjoin ℚ ({xK} : Set K) := Algebra.subset_adjoin (Set.mem_singleton xK)
    have h15 : (15 : K) ∈ Algebra.adjoin ℚ ({xK} : Set K) := by
      have := (Algebra.adjoin ℚ ({xK} : Set K)).algebraMap_mem (15 : ℚ)
      rw [map_ofNat] at this; exact this
    have h9 : ((1 / 9 : ℚ) : K) ∈ Algebra.adjoin ℚ ({xK} : Set K) :=
      (Algebra.adjoin ℚ ({xK} : Set K)).algebraMap_mem (1 / 9 : ℚ)
    have heq : tK = ((1 / 9 : ℚ) : K) * (xK - 15) := by
      simp only [xK]; push_cast; ring
    rw [heq]
    exact mul_mem h9 (sub_mem hx h15)
  have htop : Algebra.adjoin ℚ ({tK} : Set K) = ⊤ := AdjoinRoot.adjoinRoot_eq_top (f := fW)
  have hle : Algebra.adjoin ℚ ({tK} : Set K) ≤ Algebra.adjoin ℚ ({xK} : Set K) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
  rw [htop] at hle
  exact hle trivial

/- Part 2B: Explicit `Fin 3` basis, Norm, and Discriminant -/

noncomputable def pbK : PowerBasis ℚ K := AdjoinRoot.powerBasis fW_monic.ne_zero

lemma pbK_dim : pbK.dim = 3 := by rw [pbK, AdjoinRoot.powerBasis_dim, fW_natDegree]

noncomputable def b3 : Module.Basis (Fin 3) ℚ K :=
  pbK.basis.reindex (finCongr pbK_dim)

lemma b3_apply (i : Fin 3) : b3 i = tK ^ (i : ℕ) := by
  rw [b3, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  have hgen : pbK.gen = tK := AdjoinRoot.powerBasis_gen fW_monic.ne_zero
  simp [hgen]

lemma minpoly_tK : minpoly ℚ tK = fW := by
  symm
  have hroot : aeval tK fW = 0 := AdjoinRoot.aeval_eq fW ▸ by simp
  exact minpoly.unique ℚ tK fW_monic hroot fun g hg hga => by
    have hmk : AdjoinRoot.mk fW g = 0 := (AdjoinRoot.aeval_eq g).symm.trans hga
    exact Polynomial.degree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hmk) hg.ne_zero

lemma lmul_tK_matrix :
    LinearMap.toMatrix b3 b3 (Algebra.lmul ℚ K tK) =
      !![0, 0, -W.a₆; 1, 0, -W.a₄; 0, 1, -W.a₂] := by
  have hcub : tK ^ 3 = -(algebraMap ℚ K W.a₆) - algebraMap ℚ K W.a₄ * tK - algebraMap ℚ K W.a₂ * tK ^ 2 := by
    linear_combination tK_cubic
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (b3.repr (tK * b3 j)) i = _
  rw [b3_apply]
  fin_cases j <;> dsimp only
  · have h1 : tK * tK ^ 0 = b3 1 := by simp [b3_apply]
    rw [h1, b3.repr_self]
    fin_cases i <;> simp
  · have h2 : tK * tK ^ 1 = b3 2 := by simp [b3_apply, sq]
    rw [h2, b3.repr_self]
    fin_cases i <;> simp
  · have h3 : tK * tK ^ 2 = (-W.a₆) • b3 0 + (-W.a₄) • b3 1 + (-W.a₂) • b3 2 := by
      simp only [b3_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        Algebra.smul_def, map_neg]
      linear_combination hcub
    rw [h3, map_add, map_add, map_smul, map_smul, map_smul,
      b3.repr_self, b3.repr_self, b3.repr_self]
    fin_cases i <;> simp

lemma norm_sub_tK (q : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K q - tK) = fW.eval q := by
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b3]
  have hmat : LinearMap.toMatrix b3 b3 (Algebra.lmul ℚ K (algebraMap ℚ K q - tK)) =
      q • (1 : Matrix (Fin 3) (Fin 3) ℚ) - !![0, 0, -W.a₆; 1, 0, -W.a₄; 0, 1, -W.a₂] := by
    rw [map_sub, map_sub, ← lmul_tK_matrix]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (b3.repr (algebraMap ℚ K q * b3 j)) i = _
    rw [← Algebra.smul_def, map_smul, b3.repr_self]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hmat, Matrix.det_fin_three]
  simp [fW]
  ring

lemma norm_int_sub_tO (c : ℤ) :
    Algebra.norm ℤ ((c : 𝓞 K) - tO) = hZ.eval c := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  have hcoe : (((c : 𝓞 K) - tO : 𝓞 K) : K) = algebraMap ℚ K (c : ℚ) - tK := by
    change algebraMap (𝓞 K) K ((c : 𝓞 K) - tO) = _
    simp [map_sub, map_intCast, coe_tO]
  rw [hcoe, norm_sub_tK, fW_eq_map, Polynomial.eval_map, Polynomial.eval₂_at_intCast]
  simp [hZ]

lemma discr_b3_eq :
    Algebra.discr ℚ b3 = (256 * ΔEZ : ℚ) := by
  have h1 : Algebra.discr ℚ b3 = Algebra.discr ℚ pbK.basis := by
    rw [b3, Module.Basis.coe_reindex, Algebra.discr_reindex]
  rw [h1, Algebra.discr_powerBasis_eq_norm ℚ pbK, finrank_K]
  have hgen : pbK.gen = tK := rfl
  rw [hgen, minpoly_tK]
  have hderiv : aeval tK fW.derivative =
      3 * tK ^ 2 + algebraMap ℚ K (2 * W.a₂) * tK + algebraMap ℚ K W.a₄ := by
    have hd : fW.derivative = C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄ := by
      simp [fW, C_ofNat]; ring
    rw [hd]; simp
  rw [hderiv, show (-1 : ℚ) ^ (3 * (3 - 1) / 2) = -1 by norm_num]
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b3]
  have hM := lmul_tK_matrix
  have hM2 : LinearMap.toMatrix b3 b3 (Algebra.lmul ℚ K (tK ^ 2)) =
      LinearMap.toMatrix b3 b3 (Algebra.lmul ℚ K tK) * LinearMap.toMatrix b3 b3 (Algebra.lmul ℚ K tK) := by
    rw [sq, map_mul, LinearMap.toMatrix_mul]
  have hmat : LinearMap.toMatrix b3 b3
        (Algebra.lmul ℚ K (3 * tK ^ 2 + algebraMap ℚ K (2 * W.a₂) * tK + algebraMap ℚ K W.a₄)) =
      (3 : ℚ) • (!![0, 0, -W.a₆; 1, 0, -W.a₄; 0, 1, -W.a₂] * !![0, 0, -W.a₆; 1, 0, -W.a₄; 0, 1, -W.a₂]) +
      (2 * W.a₂) • !![0, 0, -W.a₆; 1, 0, -W.a₄; 0, 1, -W.a₂] +
      W.a₄ • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    have hsmul : ∀ (c : ℚ) (z : K), algebraMap ℚ K c * z = c • z := fun c z =>
      (Algebra.smul_def c z).symm
    have h3 : (3 : K) * tK ^ 2 = (3 : ℚ) • tK ^ 2 := by rw [Algebra.smul_def]; norm_num
    rw [h3, hsmul, show algebraMap ℚ K W.a₄ = W.a₄ • (1 : K) by rw [Algebra.smul_def, mul_one]]
    simp only [map_add, map_smul, hM2, hM]
    congr 2
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (b3.repr (1 * b3 j)) i = _
    rw [one_mul, b3.repr_self]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hmat]
  obtain ⟨_, ha₂, _, ha₄, ha₆⟩ := W_coeffs
  rw [ha₂, ha₄, ha₆, Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, smul_eq_mul,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, a4Z, a6Z, ΔEZ, p4N, p5N, p6N]
  norm_num

/- Part 3A: Norm parity, local valuation helper, and ramification from odd `v_p(Δ)` -/

lemma span_prime_isPrime {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)

lemma finitePrimesOver {p : ℕ} (hp : p.Prime) :
    Finite ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
  classical
  have hp0 : Ideal.span {(p : 𝓞 K)} ≠ (0 : Ideal (𝓞 K)) := by
    rw [Submodule.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  let S : Finset (Ideal (𝓞 K)) := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
  refine Finite.of_injective (fun q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) =>
      (⟨q.1, ?_⟩ : S)) (fun q₁ q₂ h => Subtype.ext (congrArg (fun x : S => x.1) h))
  rw [Multiset.mem_toFinset]
  have hmem : (p : 𝓞 K) ∈ q.1 := by
    have hlo : Ideal.span {(p : ℤ)} = q.1.comap (algebraMap ℤ (𝓞 K)) := q.2.2.over
    have : (p : ℤ) ∈ q.1.comap (algebraMap ℤ (𝓞 K)) := by
      rw [← hlo]; exact Ideal.mem_span_singleton_self (p : ℤ)
    simpa using this
  have hnebot : q.1 ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mem_bot] at hmem
    exact hp.ne_zero (Nat.cast_eq_zero.mp hmem)
  have hprime : Prime q.1 := Ideal.prime_of_isPrime hnebot q.2.1
  have hdvd : q.1 ∣ Ideal.span {(p : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem q.1).mpr hmem)
  obtain ⟨r, hr_mem, hr_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hp0 hprime.irreducible hdvd
  rw [associated_iff_eq.mp hr_assoc]
  exact hr_mem

noncomputable abbrev fintypePrimesOver {p : ℕ} (hp : p.Prime) :
    Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
  @Fintype.ofFinite _ (finitePrimesOver hp)

noncomputable def toH1 {p : ℕ} (hp : p.Prime)
    (q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := q.1
  isPrime := q.2.1
  ne_bot := by
    intro hbot
    have hmem : (p : 𝓞 K) ∈ q.1 := by
      have hlo : Ideal.span {(p : ℤ)} = q.1.comap (algebraMap ℤ (𝓞 K)) := q.2.2.over
      have : (p : ℤ) ∈ q.1.comap (algebraMap ℤ (𝓞 K)) := by
        rw [← hlo]; exact Ideal.mem_span_singleton_self (p : ℤ)
      simpa using this
    rw [hbot, Ideal.mem_bot] at hmem
    exact hp.ne_zero (Nat.cast_eq_zero.mp hmem)

lemma liesOver_of_mem_prime {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} (hPp : P.IsPrime)
    (hmem : (p : 𝓞 K) ∈ P) : P.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hpInt.ne_zero)
  refine ⟨(hmax.eq_of_le (hPp.comap _).ne_top ?_)⟩
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  simpa using hmem

lemma absNorm_prime_factorization {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : Prime P) :
    (Ideal.absNorm P).factorization p =
      letI := Classical.propDecidable (P.LiesOver (Ideal.span {(p : ℤ)}))
      if P.LiesOver (Ideal.span {(p : ℤ)}) then P.inertiaDeg ℤ else 0 := by
  classical
  have hPp : P.IsPrime := Ideal.isPrime_of_prime hP
  have hPmax : P.IsMaximal := hPp.isMaximal hP.ne_zero
  split_ifs with hlo
  · rw [← Ideal.pow_inertiaDeg p P, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one]
  · obtain ⟨q, n, _, hqP, hq, habs⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hne : q ≠ p := by
      rintro rfl
      exact hlo (liesOver_of_mem_prime hp hPp hqP)
    rw [habs, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization,
      Finsupp.single_apply, if_neg hne, mul_zero]

lemma sum_inertiaDeg_mul_count_eq_norm_factorization (a : 𝓞 K) (ha : a ≠ 0) (p : ℕ) (hp : p.Prime) :
    letI : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := fintypePrimesOver hp
    ((Algebra.norm ℤ a).natAbs).factorization p =
      ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        q.1.inertiaDeg ℤ * (Associates.mk q.1).count (Associates.mk (Ideal.span {a})).factors := by
  classical
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := fintypePrimesOver hp
  have hI0 : Ideal.span {a} ≠ (0 : Ideal (𝓞 K)) := by
    rwa [Submodule.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.absNorm_span_singleton a]
  have hprod : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).prod = Ideal.span {a} :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
  have hms : ∀ (s : Multiset (Ideal (𝓞 K))), (∀ P ∈ s, Prime P) →
      (Ideal.absNorm s.prod).factorization p =
        ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.inertiaDeg ℤ * s.count q.1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons P s ih =>
      intro hPs
      have hP : Prime P := hPs P (Multiset.mem_cons_self P s)
      have hs : ∀ Q ∈ s, Prime Q := fun Q hQ => hPs Q (Multiset.mem_cons_of_mem hQ)
      have hPnorm : Ideal.absNorm P ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
      have hsnorm : Ideal.absNorm s.prod ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff, ← Ideal.zero_eq_bot]
        intro h0
        have := Multiset.prod_eq_zero_iff.mp h0
        exact (hs 0 this).ne_zero rfl
      rw [Multiset.prod_cons, map_mul, Nat.factorization_mul hPnorm hsnorm, Finsupp.add_apply,
        ih hs, absNorm_prime_factorization hp hP]
      have hPp : P.IsPrime := Ideal.isPrime_of_prime hP
      by_cases hlo : P.LiesOver (Ideal.span {(p : ℤ)})
      · rw [if_pos hlo]
        let q₀ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨P, hPp, hlo⟩
        have hstep : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
            q.1.inertiaDeg ℤ * (P ::ₘ s).count q.1 =
              (if q = q₀ then q.1.inertiaDeg ℤ else 0) + q.1.inertiaDeg ℤ * s.count q.1 := by
          intro q
          rw [Multiset.count_cons]
          by_cases hq : q = q₀
          · subst hq; simp [q₀, mul_add]; ring
          · have hq' : q.1 ≠ P := fun heq => hq (Subtype.ext heq)
            simp [hq, hq']
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [q₀]
      · rw [if_neg hlo, zero_add]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hne : q.1 ≠ P := fun heq => hlo (heq ▸ q.2.2)
        simp [hne]
  conv_lhs => rw [← hprod]
  rw [hms _ (fun P hP => UniqueFactorizationMonoid.prime_of_normalized_factor P hP)]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  exact (Ideal.count_associates_factors_eq hI0 q.2.1 (toH1 hp q).ne_bot).symm

lemma valuationOfNeZero_eq_int_diff (w : HeightOneSpectrum (𝓞 K)) {a b : 𝓞 K}
    (ha : a ≠ 0) (hb : b ≠ 0) (u : Kˣ)
    (hu : algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b = (u : K)) :
    Multiplicative.toAdd (w.valuationOfNeZero u) =
      ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {b})).factors : ℤ) -
      ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) := by
  have h1 : (w.valuationOfNeZero u : WithZero (Multiplicative ℤ)) = w.valuation K (u : K) :=
    HeightOneSpectrum.valuationOfNeZero_eq w u
  rw [← hu, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    w.intValuation_if_neg ha, w.intValuation_if_neg hb, ← WithZero.exp_sub] at h1
  have h2 : (WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u)) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {b})).factors : ℤ) -
        ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ)) := by
    have hcoe : (WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u)) : WithZero (Multiplicative ℤ)) =
        (w.valuationOfNeZero u : WithZero (Multiplicative ℤ)) := rfl
    rw [hcoe, h1]
    congr 1
    omega
  exact WithZero.exp_inj.mp h2

lemma norm_sq_even_sum_val {u : Kˣ} {y : ℚ} (hy : y ≠ 0)
    (hnorm : Algebra.norm ℚ (u : K) = y ^ 2) (p : ℕ) (hp : p.Prime) :
    letI : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := fintypePrimesOver hp
    (2 : ℤ) ∣ ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (q.1.inertiaDeg ℤ : ℤ) * Multiplicative.toAdd ((toH1 hp q).valuationOfNeZero u) := by
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := fintypePrimesOver hp
  obtain ⟨a, b, hb', hu⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (u : K)
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb'
  have ha : a ≠ 0 := by
    intro h0
    apply u.ne_zero
    rw [← hu, h0, map_zero, zero_div]
  have hval : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      Multiplicative.toAdd ((toH1 hp q).valuationOfNeZero u) =
        ((Associates.mk q.1).count (Associates.mk (Ideal.span {b})).factors : ℤ) -
        ((Associates.mk q.1).count (Associates.mk (Ideal.span {a})).factors : ℤ) := fun q =>
    valuationOfNeZero_eq_int_diff (toH1 hp q) ha hb u hu
  simp_rw [hval, mul_sub, Finset.sum_sub_distrib]
  have hsum_eq : ∀ (c : 𝓞 K) (hc : c ≠ 0),
      (∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        (q.1.inertiaDeg ℤ : ℤ) * ((Associates.mk q.1).count (Associates.mk (Ideal.span {c})).factors : ℤ)) =
        (((Algebra.norm ℤ c).natAbs).factorization p : ℤ) := fun c hc => by
    rw [sum_inertiaDeg_mul_count_eq_norm_factorization c hc p hp, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => by push_cast; rfl
  rw [hsum_eq b hb, hsum_eq a ha]
  have hbK0 : algebraMap (𝓞 K) K b ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne_iff.mpr hb |> fun h => by simpa using h
  have hmulK : algebraMap (𝓞 K) K a = (u : K) * algebraMap (𝓞 K) K b :=
    (div_eq_iff hbK0).mp hu
  have hnq : (Algebra.norm ℤ a : ℚ) = y ^ 2 * (Algebra.norm ℤ b : ℚ) := by
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int]
    change Algebra.norm ℚ (algebraMap (𝓞 K) K a) = y ^ 2 * Algebra.norm ℚ (algebraMap (𝓞 K) K b)
    rw [hmulK, map_mul, hnorm]
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hynum : y.num ≠ 0 := Rat.num_ne_zero.mpr hy
  have hqeq : (Algebra.norm ℤ a : ℚ) * (y.den : ℚ) ^ 2 = (Algebra.norm ℤ b : ℚ) * (y.num : ℚ) ^ 2 := by
    have hydef : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    rw [hydef, div_pow] at hnq
    field_simp at hnq
    linarith
  have hzeq : Algebra.norm ℤ a * (y.den : ℤ) ^ 2 = Algebra.norm ℤ b * y.num ^ 2 := by
    exact_mod_cast hqeq
  have hneq : (Algebra.norm ℤ a).natAbs * y.den ^ 2 = (Algebra.norm ℤ b).natAbs * y.num.natAbs ^ 2 := by
    have := congrArg Int.natAbs hzeq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hfac := congrArg (fun n : ℕ => n.factorization p) hneq
  have hna_abs : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ((Algebra.norm_ne_zero_iff (R := ℤ)).mpr ha)
  have hnb_abs : (Algebra.norm ℤ b).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ((Algebra.norm_ne_zero_iff (R := ℤ)).mpr hb)
  rw [Nat.factorization_mul hna_abs (pow_ne_zero 2 y.den_nz),
      Nat.factorization_mul hnb_abs (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hynum)),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hfac
  refine ⟨(y.den.factorization p : ℤ) - (y.num.natAbs.factorization p : ℤ), ?_⟩
  omega

lemma ramified_of_odd_discr {p : ℕ} (hp : p.Prime)
    (hodd : Odd ((256 * ΔEZ).natAbs.factorization p)) :
    ∃ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), 2 ≤ q.1.ramificationIdx ℤ := by
  let bInt := NumberField.integralBasis K
  let bO := NumberField.RingOfIntegers.basis K
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 3 :=
    Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_OK, Fintype.card_fin])
  let bInt3 : Module.Basis (Fin 3) ℚ K := bInt.reindex e
  let bO3 : Module.Basis (Fin 3) ℤ (𝓞 K) := bO.reindex e
  let MZ : Matrix (Fin 3) (Fin 3) ℤ := fun i j => bO3.repr (tO ^ (j : ℕ)) i
  have hM : bInt3.toMatrix b3 = MZ.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Matrix.map_apply, Module.Basis.toMatrix_apply]
    have h1 : b3 j = algebraMap (𝓞 K) K (tO ^ (j : ℕ)) := by
      rw [b3_apply, map_pow]; rfl
    rw [h1]
    have hsum := (bO3.sum_repr (tO ^ (j : ℕ))).symm
    have hsumK : algebraMap (𝓞 K) K (tO ^ (j : ℕ)) =
        ∑ k : Fin 3, (MZ k j : ℚ) • bInt3 k := by
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [MZ, bInt3, bO3, bInt, bO, NumberField.integralBasis_apply, Algebra.smul_def]
    rw [hsumK, map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, bInt3.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    simp [Finset.sum_ite_eq']
  have hdiscr_rel : (256 * ΔEZ : ℚ) = ((MZ.det : ℤ) : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    rw [← discr_b3_eq, ← bInt3.toMatrix_map_vecMul b3, Algebra.discr_of_matrix_vecMul, hM]
    have hdet : (MZ.map (algebraMap ℤ ℚ)).det = algebraMap ℤ ℚ MZ.det :=
      (RingHom.map_det (algebraMap ℤ ℚ) MZ).symm
    have hbi : Algebra.discr ℚ bInt3 = (NumberField.discr K : ℚ) := by
      rw [NumberField.coe_discr, Module.Basis.coe_reindex, Algebra.discr_reindex]
    rw [hdet, hbi]
    simp
  have hdiscrZ : 256 * ΔEZ = MZ.det ^ 2 * NumberField.discr K := by
    exact_mod_cast hdiscr_rel
  have hΔne : (256 * ΔEZ).natAbs ≠ 0 := by
    simp [ΔEZ, p4N, p5N, p6N]
  have habs : (256 * ΔEZ).natAbs = MZ.det.natAbs ^ 2 * (NumberField.discr K).natAbs := by
    rw [hdiscrZ, Int.natAbs_mul, Int.natAbs_pow]
  have hMne : MZ.det.natAbs ≠ 0 := fun h => hΔne (by rw [habs, h]; simp)
  have hDne : (NumberField.discr K).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
  have hfac : (256 * ΔEZ).natAbs.factorization p =
      2 * MZ.det.natAbs.factorization p + (NumberField.discr K).natAbs.factorization p := by
    rw [habs, Nat.factorization_mul (pow_ne_zero 2 hMne) hDne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hoddD : Odd ((NumberField.discr K).natAbs.factorization p) := by
    rw [hfac] at hodd
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - MZ.det.natAbs.factorization p, by omega⟩
  have hposD : 0 < (NumberField.discr K).natAbs.factorization p := by
    obtain ⟨k, hk⟩ := hoddD; omega
  have hp_dvd_discr : (p : ℤ) ∣ NumberField.discr K :=
    Int.natCast_dvd.mpr ((hp.dvd_iff_one_le_factorization hDne).mpr hposD)
  have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnotunr : ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
    rwa [← NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hpInt, not_not]
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hnotunr
  push Not at hnotunr
  obtain ⟨P, hPp, hPlo, hne1⟩ := hnotunr
  have hpos : 0 < P.ramificationIdx ℤ := Ideal.ramificationIdx_pos P ℤ
  refine ⟨⟨P, hPp, hPlo⟩, ?_⟩
  change 2 ≤ P.ramificationIdx ℤ
  omega

/- Part 3B: Self-contained local valuation lemma when `w(h'(t)) = 1` -/

lemma valuation_le_one_of_int (w : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    w.valuation K (algebraMap (𝓞 K) K a) ≤ 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one a

lemma dvd_toAdd_of_valuation_eq_sq (w : HeightOneSpectrum (𝓞 K)) (u z : Kˣ)
    (h : w.valuation K (u : K) = w.valuation K (z : K) ^ 2) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have h1 : (w.valuationOfNeZero u : WithZero (Multiplicative ℤ)) =
      ((w.valuationOfNeZero z ^ 2 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, h, ← HeightOneSpectrum.valuationOfNeZero_eq]
    simp
  have h2 : w.valuationOfNeZero u = w.valuationOfNeZero z ^ 2 := WithZero.coe_injective h1
  rw [h2, toAdd_pow, nsmul_eq_mul]
  exact dvd_mul_right 2 _

lemma even_val_sub_tK_of_deriv_eq_one (w : HeightOneSpectrum (𝓞 K))
    {x y : ℚ} (h : W.Equation x y) (u : Kˣ) (hu : (u : K) = algebraMap ℚ K x - tK)
    (hderiv : w.valuation K (3 * tK ^ 2 + 2 * algebraMap ℚ K W.a₂ * tK + algebraMap ℚ K W.a₄) = 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := W_coeffs
  have hy2 : algebraMap ℚ K y ^ 2 = algebraMap ℚ K x ^ 3 + algebraMap ℚ K W.a₂ * algebraMap ℚ K x ^ 2 +
      algebraMap ℚ K W.a₄ * algebraMap ℚ K x + algebraMap ℚ K W.a₆ := by
    have heq := (W.equation_iff x y).mp h
    rw [ha₁, ha₃] at heq
    have heq' : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by linear_combination heq
    simpa [map_add, map_mul, map_pow] using congrArg (algebraMap ℚ K) heq'
  have hy0 : y ≠ 0 := by
    intro h0
    have hfx : fW.eval x = 0 := by
      have heq := (W.equation_iff x y).mp h
      rw [ha₁, ha₃, h0] at heq
      simp only [fW, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      linear_combination -heq
    have hdeg1 : (X - C x) ∣ fW := Polynomial.dvd_iff_isRoot.mpr hfx
    rcases fW_irreducible.dvd_iff.mp hdeg1 with hu1 | hdu
    · have h0' := Polynomial.natDegree_eq_zero_of_isUnit hu1
      rw [Polynomial.natDegree_X_sub_C] at h0'
      omega
    · have hle := Polynomial.natDegree_le_of_dvd hdu.dvd (Polynomial.X_sub_C_ne_zero x)
      rw [fW_natDegree, Polynomial.natDegree_X_sub_C] at hle
      omega
  have hwa2 : w.valuation K (algebraMap ℚ K W.a₂) ≤ 1 := by
    rw [ha₂]; exact valuation_le_one_of_int w 5
  have hwa4 : w.valuation K (algebraMap ℚ K W.a₄) ≤ 1 := by
    rw [ha₄]; exact valuation_le_one_of_int w a4Z
  have hwa6 : w.valuation K (algebraMap ℚ K W.a₆) ≤ 1 := by
    rw [ha₆]; exact valuation_le_one_of_int w a6Z
  have ht1 : w.valuation K tK ≤ 1 := valuation_le_one_of_int w tO
  by_cases hx1 : 1 < w.valuation K (algebraMap ℚ K x)
  · have hx0 : algebraMap ℚ K x ≠ 0 :=
      (w.valuation K).ne_zero_iff.mp (zero_lt_one.trans hx1).ne'
    have hyK0 : algebraMap ℚ K y ≠ 0 := (_root_.map_ne_zero _).mpr hy0
    have hvx0 : w.valuation K (algebraMap ℚ K x) ≠ 0 := (zero_lt_one.trans hx1).ne'
    set vx := WithZero.log (w.valuation K (algebraMap ℚ K x))
    have hvx_eq : w.valuation K (algebraMap ℚ K x) = WithZero.exp vx :=
      (WithZero.exp_log hvx0).symm
    have hvx_pos : 0 < vx := by
      rw [hvx_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx1; exact hx1
    have hvx3 : w.valuation K (algebraMap ℚ K x ^ 3 + algebraMap ℚ K W.a₂ * algebraMap ℚ K x ^ 2 +
        algebraMap ℚ K W.a₄ * algebraMap ℚ K x + algebraMap ℚ K W.a₆) =
        w.valuation K (algebraMap ℚ K x) ^ 3 := by
      have hvx3_eq : w.valuation K (algebraMap ℚ K x) ^ 3 = WithZero.exp (3 * vx) := by
        rw [hvx_eq, ← WithZero.exp_nsmul, nsmul_eq_mul]; rfl
      have hlt2 : w.valuation K (algebraMap ℚ K W.a₂ * algebraMap ℚ K x ^ 2) <
          w.valuation K (algebraMap ℚ K x) ^ 3 := by
        rw [map_mul, map_pow, hvx3_eq]
        calc w.valuation K (algebraMap ℚ K W.a₂) * w.valuation K (algebraMap ℚ K x) ^ 2
            ≤ w.valuation K (algebraMap ℚ K x) ^ 2 := mul_le_of_le_one_left' hwa2
          _ = WithZero.exp (2 * vx) := by rw [hvx_eq, ← WithZero.exp_nsmul, nsmul_eq_mul]; rfl
          _ < WithZero.exp (3 * vx) := WithZero.exp_lt_exp.mpr (by omega)
      have hlt1 : w.valuation K (algebraMap ℚ K W.a₄ * algebraMap ℚ K x) <
          w.valuation K (algebraMap ℚ K x) ^ 3 := by
        rw [map_mul, hvx3_eq]
        calc w.valuation K (algebraMap ℚ K W.a₄) * w.valuation K (algebraMap ℚ K x)
            ≤ w.valuation K (algebraMap ℚ K x) := mul_le_of_le_one_left' hwa4
          _ = WithZero.exp vx := hvx_eq
          _ < WithZero.exp (3 * vx) := WithZero.exp_lt_exp.mpr (by omega)
      have hlt0 : w.valuation K (algebraMap ℚ K W.a₆) < w.valuation K (algebraMap ℚ K x) ^ 3 := by
        rw [hvx3_eq]
        exact hwa6.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
      have h12 : w.valuation K (algebraMap ℚ K x ^ 3 + algebraMap ℚ K W.a₂ * algebraMap ℚ K x ^ 2) =
          w.valuation K (algebraMap ℚ K x) ^ 3 := by
        rw [(w.valuation K).map_add_eq_of_lt_left (by rwa [map_pow]), map_pow]
      have h123 : w.valuation K (algebraMap ℚ K x ^ 3 + algebraMap ℚ K W.a₂ * algebraMap ℚ K x ^ 2 +
          algebraMap ℚ K W.a₄ * algebraMap ℚ K x) = w.valuation K (algebraMap ℚ K x) ^ 3 := by
        rw [(w.valuation K).map_add_eq_of_lt_left (by rwa [h12]), h12]
      rw [(w.valuation K).map_add_eq_of_lt_left (by rwa [h123]), h123]
    have hvy2 : w.valuation K (algebraMap ℚ K y) ^ 2 = w.valuation K (algebraMap ℚ K x) ^ 3 := by
      rw [← map_pow, hy2, hvx3]
    have hkey : w.valuation K (u : K) =
        w.valuation K ((Units.mk0 (algebraMap ℚ K y / algebraMap ℚ K x) (div_ne_zero hyK0 hx0) : Kˣ) : K) ^ 2 := by
      rw [hu, Units.val_mk0, (w.valuation K).map_sub_eq_of_lt_left (ht1.trans_lt hx1), map_div₀, div_pow,
        hvy2, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hvx0)]
    exact dvd_toAdd_of_valuation_eq_sq w u _ hkey
  · have hxle : w.valuation K (algebraMap ℚ K x) ≤ 1 := not_lt.mp hx1
    by_cases h1 : w.valuation K (algebraMap ℚ K x - tK) = 1
    · exact dvd_toAdd_of_valuation_eq_sq w u 1 (by rw [hu, h1, Units.val_one, map_one, one_pow])
    · have hlt : w.valuation K (algebraMap ℚ K x - tK) < 1 :=
        lt_of_le_of_ne (((w.valuation K).map_sub _ _).trans (max_le hxle ht1)) h1
      have h2t : w.valuation K (algebraMap ℚ K x + 2 * tK + algebraMap ℚ K W.a₂) ≤ 1 := by
        have h2 : w.valuation K (2 * tK) ≤ 1 := by
          rw [map_mul]; exact mul_le_one' (valuation_le_one_of_int w 2) ht1
        exact ((w.valuation K).map_add _ _).trans (max_le (((w.valuation K).map_add _ _).trans (max_le hxle h2)) hwa2)
      have hlt' : w.valuation K ((algebraMap ℚ K x - tK) * (algebraMap ℚ K x + 2 * tK + algebraMap ℚ K W.a₂)) <
          w.valuation K (3 * tK ^ 2 + 2 * algebraMap ℚ K W.a₂ * tK + algebraMap ℚ K W.a₄) := by
        rw [hderiv, map_mul]
        exact (mul_le_of_le_one_right' h2t).trans_lt hlt
      have hcof : w.valuation K (algebraMap ℚ K x ^ 2 + tK * algebraMap ℚ K x + tK ^ 2 +
          algebraMap ℚ K W.a₂ * (algebraMap ℚ K x + tK) + algebraMap ℚ K W.a₄) = 1 := by
        rw [show algebraMap ℚ K x ^ 2 + tK * algebraMap ℚ K x + tK ^ 2 +
            algebraMap ℚ K W.a₂ * (algebraMap ℚ K x + tK) + algebraMap ℚ K W.a₄ =
            (algebraMap ℚ K x - tK) * (algebraMap ℚ K x + 2 * tK + algebraMap ℚ K W.a₂) +
            (3 * tK ^ 2 + 2 * algebraMap ℚ K W.a₂ * tK + algebraMap ℚ K W.a₄) by ring,
          (w.valuation K).map_add_eq_of_lt_right hlt', hderiv]
      have hfac : (algebraMap ℚ K x - tK) * (algebraMap ℚ K x ^ 2 + tK * algebraMap ℚ K x + tK ^ 2 +
          algebraMap ℚ K W.a₂ * (algebraMap ℚ K x + tK) + algebraMap ℚ K W.a₄) =
          algebraMap ℚ K y ^ 2 := by
        linear_combination -tK_cubic - hy2
      have hkey : w.valuation K (u : K) =
          w.valuation K ((Units.mk0 (algebraMap ℚ K y) ((_root_.map_ne_zero _).mpr hy0) : Kˣ) : K) ^ 2 := by
        rw [hu, Units.val_mk0, ← map_pow, ← hfac, map_mul, hcof, mul_one]
      exact dvd_toAdd_of_valuation_eq_sq w u _ hkey

/- Part 3C: Prime `p = 5` (totally ramified) -/

lemma even_val_above_5 {u : Kˣ} {y : ℚ} (hy : y ≠ 0)
    (hnorm : Algebra.norm ℚ (u : K) = y ^ 2)
    (w : HeightOneSpectrum (𝓞 K)) (hlo : w.asIdeal.LiesOver (Ideal.span {(5 : ℤ)})) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  classical
  have hp5 : Nat.Prime 5 := by norm_num
  have : (Ideal.span {(5 : ℤ)}).IsPrime := span_prime_isPrime hp5
  let : Fintype ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 K)) := fintypePrimesOver hp5
  have hram : 3 ∣ w.asIdeal.ramificationIdx ℤ := by
    let e := w.asIdeal.ramificationIdx ℤ
    have he_pos : 0 < e := Ideal.ramificationIdx_pos w.asIdeal ℤ
    have h5map : (Ideal.span {(5 : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(5 : 𝓞 K)} := by
      rw [Ideal.map_span, Set.image_singleton]; simp
    have h5ne : (Ideal.span {(5 : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
      rw [h5map, Ne, Ideal.span_singleton_eq_bot]; norm_num
    have hcount5 : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {(5 : 𝓞 K)})).factors = e := by
      rw [← h5map]
      have h1 := Ideal.ramificationIdx'_eq_ramificationIdx' (Ideal.span {(5 : ℤ)}) w.asIdeal h5ne
      have h2 := Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count h5ne w.isPrime w.ne_bot
      have h3 := Ideal.count_associates_factors_eq h5ne w.isPrime w.ne_bot
      rw [h3, ← h2, h1]
    have hv5 : w.intValuation (5 : 𝓞 K) = WithZero.exp (-(e : ℤ)) := by
      rw [w.intValuation_if_neg (by norm_num), hcount5]
    have hunit_of_ndvd : ∀ k : ℤ, ¬ ((5 : ℤ) ∣ k) → w.intValuation (k : 𝓞 K) = 1 := by
      intro k hnd
      refine le_antisymm (w.intValuation_le_one _) ?_
      by_contra hlt
      push Not at hlt
      have hmem : (k : 𝓞 K) ∈ w.asIdeal := (w.intValuation_lt_one_iff_mem (k : 𝓞 K)).mp hlt
      have hmemZ : k ∈ w.asIdeal.comap (algebraMap ℤ (𝓞 K)) := by simpa using hmem
      have hover : Ideal.span {(5 : ℤ)} = w.asIdeal.comap (algebraMap ℤ (𝓞 K)) := hlo.over
      rw [← hover, Ideal.mem_span_singleton] at hmemZ
      exact hnd hmemZ
    set k4 : ℤ := 27 * (c4Z / 25)
    set k6 : ℤ := 54 * (c6Z / 25)
    have hc4_fac : 27 * c4Z = 5 ^ 2 * k4 := by norm_num [k4, c4Z]
    have hc6_fac : 54 * c6Z = 5 ^ 2 * k6 := by norm_num [k6, c6Z]
    have hk4_nd : ¬ ((5 : ℤ) ∣ k4) := by norm_num [k4, c4Z]
    have hk6_nd : ¬ ((5 : ℤ) ∣ k6) := by norm_num [k6, c6Z]
    have hv_c4 : w.intValuation (27 * (c4Z : 𝓞 K)) = WithZero.exp (-(2 * (e : ℤ))) := by
      have : (27 * (c4Z : 𝓞 K)) = (5 : 𝓞 K) ^ 2 * (k4 : 𝓞 K) := by exact_mod_cast hc4_fac
      rw [this, map_mul, map_pow, hv5, hunit_of_ndvd k4 hk4_nd, mul_one, ← WithZero.exp_nsmul]
      congr 1; simp
    have hv_c6 : w.intValuation (54 * (c6Z : 𝓞 K)) = WithZero.exp (-(2 * (e : ℤ))) := by
      have : (54 * (c6Z : 𝓞 K)) = (5 : 𝓞 K) ^ 2 * (k6 : 𝓞 K) := by exact_mod_cast hc6_fac
      rw [this, map_mul, map_pow, hv5, hunit_of_ndvd k6 hk6_nd, mul_one, ← WithZero.exp_nsmul]
      congr 1; simp
    have hxO0 : xO ≠ 0 := by
      intro h0
      have h := xO_eq
      rw [h0] at h
      have h54 : (54 * c6Z : ℤ) = 0 := Int.cast_injective (α := 𝓞 K) (by simpa using h.symm)
      norm_num [c6Z] at h54
    set m := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {xO})).factors
    have hvx : w.intValuation xO = WithZero.exp (-(m : ℤ)) := w.intValuation_if_neg hxO0
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have h1 : w.intValuation (xO ^ 3) = 1 := by
        rw [map_pow, hvx, hm0]; simp
      have h2 : w.intValuation (27 * (c4Z : 𝓞 K) * xO + 54 * (c6Z : 𝓞 K)) < 1 := by
        refine ((w.intValuation).map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, hv_c4, hvx, hm0, Int.ofNat_zero, neg_zero, WithZero.exp_zero, mul_one]
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
        · rw [hv_c6, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      rw [xO_eq] at h1
      exact h2.ne h1
    have hlt : w.intValuation (27 * (c4Z : 𝓞 K) * xO) < w.intValuation (54 * (c6Z : 𝓞 K)) := by
      rw [map_mul, hv_c4, hvx, hv_c6, ← WithZero.exp_add, WithZero.exp_lt_exp]
      omega
    have heq_v : w.intValuation (xO ^ 3) = w.intValuation (54 * (c6Z : 𝓞 K)) := by
      rw [xO_eq, w.intValuation.map_add_eq_of_lt_right hlt]
    rw [map_pow, hvx, hv_c6, ← WithZero.exp_nsmul, WithZero.exp_inj] at heq_v
    rw [nsmul_eq_mul] at heq_v
    exact ⟨e - m, by omega⟩
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(5 : ℤ)}) (𝓞 K)
  rw [finrank_OK] at hsum
  let q₀ : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K) := ⟨w.asIdeal, w.isPrime, hlo⟩
  have hpos_e : 0 < q₀.1.ramificationIdx ℤ := Ideal.ramificationIdx_pos q₀.1 ℤ
  have hpos_f : 0 < q₀.1.inertiaDeg ℤ := Ideal.inertiaDeg_pos q₀.1 ℤ
  have hle3 : q₀.1.ramificationIdx ℤ * q₀.1.inertiaDeg ℤ ≤ 3 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun r : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K) => r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀)
  have he3 : q₀.1.ramificationIdx ℤ = 3 := by
    obtain ⟨k, hk⟩ := hram
    change q₀.1.ramificationIdx ℤ = 3 * k at hk
    have hkpos : 1 ≤ k := by omega
    nlinarith
  have hf1 : q₀.1.inertiaDeg ℤ = 1 := by nlinarith
  have huniq : ∀ q : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K), q = q₀ := by
    intro q
    by_contra hne
    have hpair : q₀.1.ramificationIdx ℤ * q₀.1.inertiaDeg ℤ +
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ ≤ 3 := by
      rw [← hsum]
      exact Finset.add_le_sum (s := Finset.univ)
        (f := fun r : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K) => r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀) (Finset.mem_univ q) (Ne.symm hne)
    have hqpos : 0 < q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
      Nat.mul_pos (Ideal.ramificationIdx_pos q.1 ℤ) (Ideal.inertiaDeg_pos q.1 ℤ)
    rw [he3, hf1] at hpair
    omega
  have hpar := norm_sq_even_sum_val hy hnorm 5 hp5
  have hsing : (Finset.univ : Finset ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 K))) = {q₀} := by
    ext q; simp [huniq q]
  rw [hsing, Finset.sum_singleton, hf1, Nat.cast_one, one_mul] at hpar
  exact hpar

/- Part 3D: Multiplicative primes (`p ∣ ΔE` and `p ∤ c4Z`) -/

lemma hZ_729_id :
    (729 : ℤ[X]) * hZ =
      (9 * X + 15) ^ 3 - C (27 * c4Z) * (9 * X + 15) - C (54 * c6Z) := by
  have hc1 : (729 : ℤ) * a4Z = 3 * 9 * 15 ^ 2 - 27 * c4Z * 9 := by norm_num [a4Z, c4Z]
  have hc0 : (729 : ℤ) * a6Z = 15 ^ 3 - 27 * c4Z * 15 - 54 * c6Z := by norm_num [a6Z, c4Z, c6Z]
  have hc1p : C (729 : ℤ) * C a4Z = C (3 * 9 * 15 ^ 2 - 27 * c4Z * 9) := by rw [← map_mul, hc1]
  have hc0p : C (729 : ℤ) * C a6Z = C (15 ^ 3 - 27 * c4Z * 15 - 54 * c6Z) := by rw [← map_mul, hc0]
  simp only [hZ]
  have hC729 : (729 : ℤ[X]) = C 729 := by simp
  rw [hC729, mul_add, mul_add, mul_add, ← mul_assoc (C 729), ← mul_assoc (C 729), hc1p, hc0p]
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

private lemma a4Z_mod_2 : (a4Z : ZMod 2) = 0 := by decide
private lemma a6Z_mod_2 : (a6Z : ZMod 2) = 0 := by decide
private lemma a4Z_mod_3 : (a4Z : ZMod 3) = 1 := by decide
private lemma a6Z_mod_3 : (a6Z : ZMod 3) = 0 := by decide
private lemma five_mod_2 : (5 : ZMod 2) = 1 := by decide
private lemma two_mod_2 : (2 : ZMod 2) = 0 := by decide
private lemma five_mod_3 : (5 : ZMod 3) = 2 := by decide
private lemma three_mod_3 : (3 : ZMod 3) = 0 := by decide

lemma hZ_map_zmod (p : ℕ) :
    hZ.map (Int.castRingHom (ZMod p)) =
      X ^ 3 + C (5 : ZMod p) * X ^ 2 + C (a4Z : ZMod p) * X + C (a6Z : ZMod p) := by
  simp only [hZ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  simp

lemma cubic_factor_mod_p {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ ΔEZ) (hndvd : ¬ ((p : ℤ) ∣ c4Z)) :
    ∃ t₀ t₁ : ℤ, (t₀ : ZMod p) ≠ (t₁ : ZMod p) ∧
      hZ.map (Int.castRingHom (ZMod p)) =
        (X - C (t₀ : ZMod p)) * (X - C (t₁ : ZMod p)) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨1, 0, by decide, ?_⟩
    rw [hZ_map_zmod 2, a4Z_mod_2, a6Z_mod_2]
    have h2p : (2 : (ZMod 2)[X]) = 0 := by rw [← C_ofNat, two_mod_2]; simp
    rw [five_mod_2]
    simp only [map_zero, zero_mul, add_zero, map_one, one_mul, Int.cast_one, Int.cast_zero, sub_zero]
    linear_combination X ^ 2 * h2p
  by_cases hp3 : p = 3
  · subst hp3
    refine ⟨0, 2, by decide, ?_⟩
    rw [hZ_map_zmod 3, a4Z_mod_3, a6Z_mod_3]
    have h3p : (3 : (ZMod 3)[X]) = 0 := by rw [← C_ofNat, three_mod_3]; simp
    rw [five_mod_3]
    simp only [map_zero, add_zero, map_one, one_mul, Int.cast_zero, Int.cast_ofNat, sub_zero, C_ofNat]
    linear_combination (2 * X ^ 2 - X) * h3p
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0; exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)))
  have hc4ne : (c4Z : ZMod p) ≠ 0 := by
    intro h0; exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c4Z p).mp h0)
  have hΔ0 : (ΔEZ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ΔEZ p).mpr hdvd
  have hrel : (c4Z : ZMod p) ^ 3 = (c6Z : ZMod p) ^ 2 := by
    have h := congrArg (Int.castRingHom (ZMod p)) c4_c6_Δ_rel
    simp only [map_sub, map_pow, map_mul, eq_intCast, hΔ0, mul_zero] at h
    linear_combination h
  have hc6ne : (c6Z : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hrel
    exact pow_ne_zero 3 hc4ne hrel
  let r : ZMod p := 3 * (c6Z : ZMod p) / (c4Z : ZMod p)
  have hr2 : r ^ 2 = 9 * (c4Z : ZMod p) := by
    dsimp only [r]; field_simp; linear_combination -9 * hrel
  have hr3 : r ^ 3 = 27 * (c6Z : ZMod p) := by
    rw [pow_succ, hr2]; dsimp only [r]; field_simp; ring
  let u₀ : ZMod p := (2 * r - 15) / 9
  let u₁ : ZMod p := (-r - 15) / 9
  refine ⟨(u₀.val : ℤ), (u₁.val : ℤ), ?_, ?_⟩
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    intro heq
    have h9 : (9 : ZMod p) ≠ 0 := by rw [show (9 : ZMod p) = 3 * 3 by ring]; exact mul_ne_zero h3ne h3ne
    have h3r : 3 * r = 0 := by
      have : u₀ - u₁ = 0 := sub_eq_zero.mpr heq
      dsimp only [u₀, u₁] at this
      have hmul := congrArg (· * (9 : ZMod p)) this
      field_simp at hmul
      linear_combination hmul
    have hr0 : r = 0 := (mul_eq_zero.mp h3r).resolve_left h3ne
    dsimp only [r] at hr0
    exact mul_ne_zero h3ne hc6ne ((div_eq_zero_iff.mp hr0).resolve_right hc4ne)
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h729 : (729 : ZMod p) ≠ 0 := by
      rw [show (729 : ZMod p) = 3 ^ 6 by norm_num]; exact pow_ne_zero 6 h3ne
    have h9 : (9 : ZMod p) ≠ 0 := by rw [show (9 : ZMod p) = 3 * 3 by ring]; exact mul_ne_zero h3ne h3ne
    have hu0 : 9 * u₀ + 15 = 2 * r := by dsimp only [u₀]; field_simp; ring
    have hu1 : 9 * u₁ + 15 = -r := by dsimp only [u₁]; field_simp; ring
    have h1 : 9 * (X - C u₀) = (9 * X + 15) - C (2 * r) := by
      rw [← hu0]; simp only [map_add, map_mul, C_ofNat]; ring
    have h2 : 9 * (X - C u₁) = (9 * X + 15) + C r := by
      have hnr : C r = -C (-r) := by simp
      rw [hnr, ← hu1]; simp only [map_add, map_mul, C_ofNat]; ring
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hZ_729_id
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom] at hmap
    have hmap' : 729 * hZ.map (Int.castRingHom (ZMod p)) =
        (9 * X + 15) ^ 3 - C (27 * (c4Z : ZMod p)) * (9 * X + 15) - C (54 * (c6Z : ZMod p)) := by
      have h1 : ((27 * c4Z : ℤ) : ZMod p) = 27 * (c4Z : ZMod p) := by push_cast; rfl
      have h2 : ((54 * c6Z : ℤ) : ZMod p) = 54 * (c6Z : ZMod p) := by push_cast; rfl
      rwa [h1, h2] at hmap
    have hfact_X : (9 * X + 15) ^ 3 - C (27 * (c4Z : ZMod p)) * (9 * X + 15) - C (54 * (c6Z : ZMod p)) =
        729 * ((X - C u₀) * (X - C u₁) ^ 2) := by
      have h27 : 27 * (c4Z : ZMod p) = 3 * r ^ 2 := by rw [hr2]; ring
      have h54 : 54 * (c6Z : ZMod p) = 2 * r ^ 3 := by rw [hr3]; ring
      rw [h27, h54]
      calc (9 * X + 15) ^ 3 - C (3 * r ^ 2) * (9 * X + 15) - C (2 * r ^ 3)
          = ((9 * X + 15) - C (2 * r)) * ((9 * X + 15) + C r) ^ 2 := by
            simp only [map_mul, map_pow, C_ofNat]; ring
        _ = (9 * (X - C u₀)) * (9 * (X - C u₁)) ^ 2 := by rw [h1, h2]
        _ = 729 * ((X - C u₀) * (X - C u₁) ^ 2) := by ring
    have hEq : C (729 : ZMod p) * hZ.map (Int.castRingHom (ZMod p)) =
        C (729 : ZMod p) * ((X - C u₀) * (X - C u₁) ^ 2) := by
      rw [C_ofNat]
      exact hmap'.trans hfact_X
    exact mul_left_cancel₀ (C_ne_zero.mpr h729) hEq

lemma exists_two_primes_above_mult {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ ΔEZ) (hndvd : ¬ ((p : ℤ) ∣ c4Z)) :
    ∃ q₀ q₁ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      q₀ ≠ q₁ ∧
      (toH1 hp q₀).valuation K (3 * tK ^ 2 + 2 * algebraMap ℚ K W.a₂ * tK + algebraMap ℚ K W.a₄) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t₀, t₁, hne, hfac⟩ := cubic_factor_mod_p hp hdvd hndvd
  have hev0 : (p : ℤ) ∣ hZ.eval t₀ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (Polynomial.eval (t₀ : ZMod p)) hfac
    simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using h
  have hev1 : (p : ℤ) ∣ hZ.eval t₁ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congrArg (Polynomial.eval (t₁ : ZMod p)) hfac
    simpa [Polynomial.eval_map, Polynomial.eval₂_at_intCast] using h
  have hex_prime : ∀ c : ℤ, (p : ℤ) ∣ hZ.eval c →
      ∃ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (c : 𝓞 K) - tO ∈ q.1 := by
    intro c hc
    have hdvd_abs : p ∣ Ideal.absNorm (Ideal.span {(c : 𝓞 K) - tO}) := by
      rw [Ideal.absNorm_span_singleton, norm_int_sub_tO]
      exact Int.natCast_dvd.mp hc
    obtain ⟨P, hPmax, hPunder, hPdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hdvd_abs
    refine ⟨⟨P, hPmax.isPrime, ⟨hPunder.symm⟩⟩, ?_⟩
    exact (Ideal.dvd_iff_le.mp hPdvd) (Ideal.mem_span_singleton_self _)
  obtain ⟨q₀, hq₀⟩ := hex_prime t₀ hev0
  obtain ⟨q₁, hq₁⟩ := hex_prime t₁ hev1
  have hqne : q₀ ≠ q₁ := by
    intro heq
    subst heq
    have hdiff : ((t₀ - t₁ : ℤ) : 𝓞 K) ∈ q₀.1 := by
      have : ((t₀ - t₁ : ℤ) : 𝓞 K) = ((t₀ : 𝓞 K) - tO) - ((t₁ : 𝓞 K) - tO) := by push_cast; ring
      rw [this]
      exact q₀.1.sub_mem hq₀ hq₁
    have hmemZ : t₀ - t₁ ∈ q₀.1.comap (algebraMap ℤ (𝓞 K)) := by simpa using hdiff
    have hover : Ideal.span {(p : ℤ)} = q₀.1.comap (algebraMap ℤ (𝓞 K)) := q₀.2.2.over
    rw [← hover, Ideal.mem_span_singleton] at hmemZ
    apply hne
    have h0 : ((t₀ - t₁ : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hmemZ
    push_cast at h0
    exact sub_eq_zero.mp h0
  refine ⟨q₀, q₁, hqne, ?_⟩
  let dO : 𝓞 K := 3 * tO ^ 2 + 10 * tO + (a4Z : 𝓞 K)
  have hdO_coe : algebraMap (𝓞 K) K dO =
      3 * tK ^ 2 + 2 * algebraMap ℚ K W.a₂ * tK + algebraMap ℚ K W.a₄ := by
    obtain ⟨_, ha₂, _, ha₄, _⟩ := W_coeffs
    rw [ha₂, ha₄]
    simp only [dO, map_add, map_mul, map_pow, map_ofNat, map_intCast, coe_tO]
    ring
  rw [← hdO_coe, HeightOneSpectrum.valuation_of_algebraMap]
  refine le_antisymm ((toH1 hp q₀).intValuation_le_one dO) ?_
  by_contra hlt
  push Not at hlt
  have hdmem : dO ∈ q₀.1 := ((toH1 hp q₀).intValuation_lt_one_iff_mem dO).mp hlt
  have hcongr : ((3 * t₀ ^ 2 + 10 * t₀ + a4Z : ℤ) : 𝓞 K) - dO ∈ q₀.1 := by
    have hfac2 : ((3 * t₀ ^ 2 + 10 * t₀ + a4Z : ℤ) : 𝓞 K) - dO =
        ((t₀ : 𝓞 K) - tO) * (3 * ((t₀ : 𝓞 K) + tO) + 10) := by
      simp only [dO]; push_cast; ring
    rw [hfac2]
    exact q₀.1.mul_mem_right _ hq₀
  have hval_mem : ((3 * t₀ ^ 2 + 10 * t₀ + a4Z : ℤ) : 𝓞 K) ∈ q₀.1 := by
    have : ((3 * t₀ ^ 2 + 10 * t₀ + a4Z : ℤ) : 𝓞 K) =
        (((3 * t₀ ^ 2 + 10 * t₀ + a4Z : ℤ) : 𝓞 K) - dO) + dO := by ring
    rw [this]
    exact q₀.1.add_mem hcongr hdmem
  have hmemZ : 3 * t₀ ^ 2 + 10 * t₀ + a4Z ∈ q₀.1.comap (algebraMap ℤ (𝓞 K)) := by simpa using hval_mem
  have hover : Ideal.span {(p : ℤ)} = q₀.1.comap (algebraMap ℤ (𝓞 K)) := q₀.2.2.over
  rw [← hover, Ideal.mem_span_singleton] at hmemZ
  have hder0 : ((3 * t₀ ^ 2 + 10 * t₀ + a4Z : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hmemZ
  have hder_eq : (Polynomial.derivative (hZ.map (Int.castRingHom (ZMod p)))).eval (t₀ : ZMod p) =
      ((t₀ : ZMod p) - (t₁ : ZMod p)) ^ 2 := by
    rw [hfac, derivative_mul, derivative_pow, derivative_X_sub_C]
    simp
  have hder_lhs : (Polynomial.derivative (hZ.map (Int.castRingHom (ZMod p)))).eval (t₀ : ZMod p) =
      ((3 * t₀ ^ 2 + 10 * t₀ + a4Z : ℤ) : ZMod p) := by
    rw [hZ_map_zmod p]
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C,
      eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero]
    push_cast; ring
  rw [hder_lhs, hder0] at hder_eq
  exact pow_ne_zero 2 (sub_ne_zero.mpr hne) hder_eq.symm

lemma even_val_above_ramified_mult {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ ΔEZ) (hndvd : ¬ ((p : ℤ) ∣ c4Z))
    (hodd : Odd ((256 * ΔEZ).natAbs.factorization p))
    {x y : ℚ} (h : W.Equation x y) (hy : y ≠ 0) (u : Kˣ)
    (hu : (u : K) = algebraMap ℚ K x - tK) (hnorm : Algebra.norm ℚ (u : K) = y ^ 2)
    (q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    (2 : ℤ) ∣ Multiplicative.toAdd ((toH1 hp q).valuationOfNeZero u) := by
  classical
  have : (Ideal.span {(p : ℤ)}).IsPrime := span_prime_isPrime hp
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := fintypePrimesOver hp
  obtain ⟨q₀, q₁, hne, hderiv0⟩ := exists_two_primes_above_mult hp hdvd hndvd
  obtain ⟨qr, hram⟩ := ramified_of_odd_discr hp hodd
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [finrank_OK] at hsum
  have hpos : ∀ r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      1 ≤ r.1.ramificationIdx ℤ ∧ 1 ≤ r.1.inertiaDeg ℤ := fun r =>
    ⟨Ideal.ramificationIdx_pos r.1 ℤ, Ideal.inertiaDeg_pos r.1 ℤ⟩
  have hpair : ∀ r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), r = q₀ ∨ r = q₁ := by
    intro r
    by_contra hnr
    push Not at hnr
    have hle : ∑ s ∈ ({q₀, q₁, r} : Finset _), s.1.ramificationIdx ℤ * s.1.inertiaDeg ℤ ≤ 3 := by
      rw [← hsum]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hsum3 : q₀.1.ramificationIdx ℤ * q₀.1.inertiaDeg ℤ +
        q₁.1.ramificationIdx ℤ * q₁.1.inertiaDeg ℤ +
        r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ ≤ 3 := by
      simpa [Finset.sum_insert, hne, hnr.1.symm, hnr.2.symm, add_assoc] using hle
    have hq0 := hpos q₀; have hq1 := hpos q₁; have hqr' := hpos r
    have hqr_in : qr = q₀ ∨ qr = q₁ ∨ qr = r := by
      by_contra h4
      push Not at h4
      have h4le : ∑ s ∈ ({q₀, q₁, r, qr} : Finset _), s.1.ramificationIdx ℤ * s.1.inertiaDeg ℤ ≤ 3 := by
        rw [← hsum]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne,
        hnr.1.symm, hnr.2.symm, h4.1.symm, h4.2.1.symm, h4.2.2.symm, or_self,
        not_false_eq_true, Finset.sum_singleton] at h4le
      have := hpos qr
      nlinarith
    rcases hqr_in with rfl | rfl | rfl <;> nlinarith
  have huniv : (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))) = {q₀, q₁} := by
    ext r; simp [hpair r]
  rw [huniv, Finset.sum_pair hne] at hsum
  have hq0 := hpos q₀; have hq1 := hpos q₁
  have hram2 : 2 ≤ q₀.1.ramificationIdx ℤ ∨ 2 ≤ q₁.1.ramificationIdx ℤ := by
    rcases hpair qr with rfl | rfl
    · exact Or.inl hram
    · exact Or.inr hram
  have hf0 : q₀.1.inertiaDeg ℤ = 1 := by rcases hram2 with h2 | h2 <;> nlinarith
  have hf1 : q₁.1.inertiaDeg ℤ = 1 := by rcases hram2 with h2 | h2 <;> nlinarith
  have hev0 : (2 : ℤ) ∣ Multiplicative.toAdd ((toH1 hp q₀).valuationOfNeZero u) :=
    even_val_sub_tK_of_deriv_eq_one (toH1 hp q₀) h u hu hderiv0
  have hpar := norm_sq_even_sum_val hy hnorm p hp
  rw [huniv, Finset.sum_pair hne, hf0, hf1, Nat.cast_one, one_mul, one_mul] at hpar
  rcases hpair q with rfl | rfl
  · exact hev0
  · obtain ⟨k, hk⟩ := hev0
    obtain ⟨m, hm⟩ := hpar
    exact ⟨m - k, by omega⟩

lemma even_val_above_mult_of_distinguished {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ ΔEZ) (hndvd : ¬ ((p : ℤ) ∣ c4Z)) :
    ∃ q₁ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ∀ {x y : ℚ}, W.Equation x y → y ≠ 0 → ∀ u : Kˣ,
        (u : K) = algebraMap ℚ K x - tK → Algebra.norm ℚ (u : K) = y ^ 2 →
        (2 : ℤ) ∣ Multiplicative.toAdd ((toH1 hp q₁).valuationOfNeZero u) →
        ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
          (2 : ℤ) ∣ Multiplicative.toAdd ((toH1 hp q).valuationOfNeZero u) := by
  classical
  have : (Ideal.span {(p : ℤ)}).IsPrime := span_prime_isPrime hp
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := fintypePrimesOver hp
  obtain ⟨q₀, q₁, hne, hderiv0⟩ := exists_two_primes_above_mult hp hdvd hndvd
  refine ⟨q₁, fun {x y} h hy u hu hnorm hev1 q => ?_⟩
  by_cases hq0 : q = q₀
  · rw [hq0]; exact even_val_sub_tK_of_deriv_eq_one (toH1 hp q₀) h u hu hderiv0
  by_cases hq1 : q = q₁
  · rw [hq1]; exact hev1
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
  rw [finrank_OK] at hsum
  have hpos : ∀ r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      1 ≤ r.1.ramificationIdx ℤ ∧ 1 ≤ r.1.inertiaDeg ℤ := fun r =>
    ⟨Ideal.ramificationIdx_pos r.1 ℤ, Ideal.inertiaDeg_pos r.1 ℤ⟩
  have htriple : ∀ r : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), r = q₀ ∨ r = q₁ ∨ r = q := by
    intro r
    by_contra hnr
    push Not at hnr
    have h4le : ∑ s ∈ ({q₀, q₁, q, r} : Finset _), s.1.ramificationIdx ℤ * s.1.inertiaDeg ℤ ≤ 3 := by
      rw [← hsum]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne,
      Ne.symm hq0, Ne.symm hq1, Ne.symm hnr.1, Ne.symm hnr.2.1, Ne.symm hnr.2.2,
      or_self, not_false_eq_true, Finset.sum_singleton] at h4le
    have := hpos q₀; have := hpos q₁; have := hpos q; have := hpos r
    nlinarith
  have huniv : (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))) = {q₀, q₁, q} := by
    ext r; simp [htriple r]
  rw [huniv] at hsum
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne,
    Ne.symm hq0, Ne.symm hq1, or_self, not_false_eq_true, Finset.sum_singleton] at hsum
  have h0 := hpos q₀; have h1 := hpos q₁; have hq := hpos q
  have hf0 : q₀.1.inertiaDeg ℤ = 1 := by nlinarith
  have hf1 : q₁.1.inertiaDeg ℤ = 1 := by nlinarith
  have hfq : q.1.inertiaDeg ℤ = 1 := by nlinarith
  have hev0 : (2 : ℤ) ∣ Multiplicative.toAdd ((toH1 hp q₀).valuationOfNeZero u) :=
    even_val_sub_tK_of_deriv_eq_one (toH1 hp q₀) h u hu hderiv0
  have hpar := norm_sq_even_sum_val hy hnorm p hp
  rw [huniv] at hpar
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne,
    Ne.symm hq0, Ne.symm hq1, or_self, not_false_eq_true, Finset.sum_singleton,
    hf0, hf1, hfq, Nat.cast_one, one_mul] at hpar
  obtain ⟨k0, hk0⟩ := hev0
  obtain ⟨k1, hk1⟩ := hev1
  obtain ⟨m, hm⟩ := hpar
  exact ⟨m - k0 - k1, by omega⟩

/- Part 3E: Good primes (`p ∤ 2 * ΔEZ`) -/

lemma even_val_above_good_prime {p : ℕ}
    (hndvd : ¬ ((p : ℤ) ∣ 256 * ΔEZ))
    {x y : ℚ} (h : W.Equation x y) (u : Kˣ) (hu : (u : K) = algebraMap ℚ K x - tK)
    (w : HeightOneSpectrum (𝓞 K)) (hlo : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  refine even_val_sub_tK_of_deriv_eq_one w h u hu ?_
  let dO : 𝓞 K := 3 * tO ^ 2 + 10 * tO + (a4Z : 𝓞 K)
  let cO : 𝓞 K := (2 * 5 ^ 2 - 6 * (a4Z : 𝓞 K)) * tO ^ 2 +
    (2 * 5 ^ 3 - 7 * 5 * (a4Z : 𝓞 K) + 9 * (a6Z : 𝓞 K)) * tO +
    (5 ^ 2 * (a4Z : 𝓞 K) - 4 * (a4Z : 𝓞 K) ^ 2 + 3 * 5 * (a6Z : 𝓞 K))
  have hmul : dO * cO = ((256 * ΔEZ : ℤ) : 𝓞 K) := by
    have hdiscr_id : (5 : ℤ) ^ 2 * a4Z ^ 2 - 4 * a4Z ^ 3 - 4 * 5 ^ 3 * a6Z -
        27 * a6Z ^ 2 + 18 * 5 * a4Z * a6Z = 256 * ΔEZ := by
      norm_num [a4Z, a6Z, ΔEZ, p4N, p5N, p6N]
    have hcub := tO_cubic
    dsimp only [dO, cO]
    have hcast : ((256 * ΔEZ : ℤ) : 𝓞 K) =
        5 ^ 2 * (a4Z : 𝓞 K) ^ 2 - 4 * (a4Z : 𝓞 K) ^ 3 - 4 * 5 ^ 3 * (a6Z : 𝓞 K) -
        27 * (a6Z : 𝓞 K) ^ 2 + 18 * 5 * (a4Z : 𝓞 K) * (a6Z : 𝓞 K) := by
      exact_mod_cast hdiscr_id.symm
    rw [hcast]
    linear_combination ((18 * (a4Z : 𝓞 K) - 6 * 5 ^ 2) * tO +
      (15 * 5 * (a4Z : 𝓞 K) - 4 * 5 ^ 3 - 27 * (a6Z : 𝓞 K))) * (-hcub)
  have hdO_coe : algebraMap (𝓞 K) K dO =
      3 * tK ^ 2 + 2 * algebraMap ℚ K W.a₂ * tK + algebraMap ℚ K W.a₄ := by
    obtain ⟨_, ha₂, _, ha₄, _⟩ := W_coeffs
    rw [ha₂, ha₄]
    simp only [dO, map_add, map_mul, map_pow, map_ofNat, map_intCast, coe_tO]
    ring
  rw [← hdO_coe, HeightOneSpectrum.valuation_of_algebraMap]
  refine le_antisymm (w.intValuation_le_one dO) ?_
  by_contra hlt
  push Not at hlt
  have hmem : dO ∈ w.asIdeal := (w.intValuation_lt_one_iff_mem dO).mp hlt
  have hmem2 : ((256 * ΔEZ : ℤ) : 𝓞 K) ∈ w.asIdeal := hmul ▸ w.asIdeal.mul_mem_right cO hmem
  have hmemZ : 256 * ΔEZ ∈ w.asIdeal.comap (algebraMap ℤ (𝓞 K)) := by simpa using hmem2
  have hover : Ideal.span {(p : ℤ)} = w.asIdeal.comap (algebraMap ℤ (𝓞 K)) := hlo.over
  rw [← hover, Ideal.mem_span_singleton] at hmemZ
  exact hndvd hmemZ

/- Part 3F: Unit group rank ≤ 2 & positive-norm unit classes mod squares ≤ 4 -/

lemma units_rank_le_two : NumberField.Units.rank K ≤ 2 := by
  classical
  have hsurj : Function.Surjective (NumberField.InfinitePlace.mk (K := K)) := fun v =>
    let ⟨φ, hφ⟩ := v.2
    ⟨φ, Subtype.ext hφ⟩
  have hcard_le : Fintype.card (NumberField.InfinitePlace K) ≤ Fintype.card (K →+* ℂ) :=
    Fintype.card_le_of_surjective _ hsurj
  have hcard_emb : Fintype.card (K →+* ℂ) = 3 := by
    rw [NumberField.Embeddings.card K ℂ, finrank_K]
  rw [NumberField.Units.rank]
  omega


/- Part 4: Global 2-descent bound combining Parts 0-3 -/

instance : E.IsElliptic := inferInstanceAs claudeAlpogeHowell31.IsElliptic

instance : W.IsElliptic := W_isElliptic

instance : W.IsCharNeTwoNF where
  a₁ := W_coeffs.1
  a₃ := W_coeffs.2.2.1

lemma eval_f_ne_zero (x : ℚ) : W.f.eval x ≠ 0 := by
  intro h0
  have hdvd : (X - C x) ∣ W.f := Polynomial.dvd_iff_isRoot.mpr h0
  obtain ⟨g, hg⟩ := hdvd
  rcases fW_irreducible.isUnit_or_isUnit hg with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at this
    omega
  · have hg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg := congrArg Polynomial.natDegree hg
    have hf0 : W.f ≠ 0 := fW_monic.ne_zero
    have hx0 : X - C x ≠ 0 := Polynomial.X_sub_C_ne_zero x
    have hgne : g ≠ 0 := fun h' => hf0 (by rw [hg, h', mul_zero])
    rw [fW_natDegree, Polynomial.natDegree_mul hx0 hgne, Polynomial.natDegree_X_sub_C, hg0] at hdeg
    omega

lemma index_E_eq_card_range_μ :
    (nsmulAddMonoidHom (α := claudeAlpogeHowell31.Point) 2).range.index = Nat.card W.μ.range := by
  let e : W.Point ≃+ E.Point := WeierstrassCurve.Affine.Point.equivVariableChange (W := E) VC
  have hmap : (nsmulAddMonoidHom (α := W.Point) 2).range.map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := E.Point) 2).range := by
    ext P
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩
      exact ⟨e Q, (map_nsmul e 2 Q).symm⟩
    · rintro ⟨Q, rfl⟩
      exact ⟨2 • e.symm Q, ⟨e.symm Q, rfl⟩, by rw [map_nsmul]; exact congrArg (2 • ·) (e.apply_symm_apply Q)⟩
  have hidx1 : (nsmulAddMonoidHom (α := E.Point) 2).range.index =
      (nsmulAddMonoidHom (α := W.Point) 2).range.index := by
    change Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) =
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    exact Nat.card_congr (QuotientAddGroup.congr _ _ e hmap).symm.toEquiv
  change (nsmulAddMonoidHom (α := E.Point) 2).range.index = Nat.card W.μ.range
  rw [hidx1]
  let μAdd : W.Point →+ Additive W.μ.range :=
    { toFun := fun P => Additive.ofMul ⟨W.μ (Multiplicative.ofAdd P), ⟨Multiplicative.ofAdd P, rfl⟩⟩
      map_zero' := by
        apply Additive.toMul.injective
        apply Subtype.ext
        simp
      map_add' := fun P Q => by
        apply Additive.toMul.injective
        apply Subtype.ext
        simp }
  have hker : μAdd.ker = (nsmulAddMonoidHom (α := W.Point) 2).range := by
    ext P
    have h1 : P ∈ μAdd.ker ↔ Multiplicative.ofAdd P ∈ W.μ.ker := by
      simp [μAdd, AddMonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]
    rw [h1, W.ker_μ_eq]
    rfl
  have hsurj : Function.Surjective μAdd := by
    intro y
    obtain ⟨P', hP'⟩ := (Additive.toMul y).2
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
    refine ⟨P, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    exact hP'
  rw [← hker]
  change Nat.card (W.Point ⧸ μAdd.ker) = Nat.card W.μ.range
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective μAdd hsurj).toEquiv]
  exact Nat.card_congr Additive.toMul

lemma mem_range_μ_cases {m : W.M} (hm : m ∈ W.μ.range) :
    m = 1 ∨ ∃ (x y : ℚ) (_ : W.Equation x y) (_ : y ≠ 0) (u : Kˣ),
      (u : K) = algebraMap ℚ K x - tK ∧
      Algebra.norm ℚ (u : K) = y ^ 2 ∧
      m = QuotientGroup.mk u := by
  obtain ⟨P', rfl⟩ := hm
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [W.μ_apply]
  match P with
  | 0 => exact Or.inl W.μ₀_zero
  | .some x y h =>
    right
    have hx : W.f.eval x ≠ 0 := eval_f_ne_zero x
    have hy : y ≠ 0 := W.ne_zero_of_eval_f_ne_zero h.1 hx
    let u : Kˣ := (WeierstrassCurve.Affine.isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit
    have hu : (u : K) = algebraMap ℚ K x - tK := by
      change AdjoinRoot.mk W.f (C x - X) = algebraMap ℚ K x - tK
      rw [map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl
    refine ⟨x, y, h.1, hy, u, hu, ?_, ?_⟩
    · rw [hu, norm_sub_tK]
      exact (W.equation_iff_eval_f_eq_sq x y).mp h.1
    · rw [W.μ₀_some, W.μX_of_eval_f_ne_zero hx]

lemma norm_unit_ne_zero (w : Kˣ) : Algebra.norm ℚ (w : K) ≠ 0 := by
  have h : Algebra.norm ℚ (w : K) * Algebra.norm ℚ ((w⁻¹ : Kˣ) : K) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  exact left_ne_zero_of_mul_eq_one h

lemma pos_norm_of_mem_range_μ {m : W.M} (hm : m ∈ W.μ.range) (u : Kˣ)
    (hu : (QuotientGroup.mk u : Units.modPow K 2) = m) :
    0 < Algebra.norm ℚ (u : K) := by
  rcases mem_range_μ_cases hm with rfl | ⟨_, y, _, hy, u₁, _, hnorm₁, hm₁⟩
  · obtain ⟨w, hw⟩ := (Units.modPow.mk_eq_one_iff (u := u) 2).mp hu
    rw [← hw, Units.val_pow_eq_pow_val, map_pow]
    exact sq_pos_of_ne_zero (norm_unit_ne_zero w)
  · rw [hm₁] at hu
    obtain ⟨w, hw⟩ := (Units.modPow.mk_eq_mk_iff (u := u₁) (v := u) 2).mp hu.symm
    rw [hw, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hnorm₁]
    exact mul_pos (sq_pos_of_ne_zero hy) (sq_pos_of_ne_zero (norm_unit_ne_zero w))

/- Prime factorization of `256 * ΔEZ` using Part 1 certificates -/

def ΔN : ℕ :=
  2 ^ 23 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 * 37 ^ 2 *
  41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * p4N * p5N * p6N

lemma natAbs_256_ΔEZ : (256 * ΔEZ).natAbs = ΔN := by
  have h : (256 * ΔEZ : ℤ) = (ΔN : ℤ) := by
    simp only [ΔEZ, ΔN]; push_cast; ring
  rw [h, Int.natAbs_natCast]

private lemma fac_prime_pow {q : ℕ} (hq : q.Prime) (k p : ℕ) :
    (q ^ k).factorization p = if p = q then k else 0 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization,
    Finsupp.single_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma fac_mul_prime_pow {a q k : ℕ} (ha : a ≠ 0) (hq : q.Prime) (p : ℕ) :
    (a * q ^ k).factorization p = a.factorization p + (if p = q then k else 0) := by
  rw [Nat.factorization_mul ha (pow_ne_zero k hq.ne_zero), Finsupp.add_apply, fac_prime_pow hq k p]

private lemma fac_mul_prime {a q : ℕ} (ha : a ≠ 0) (hq : q.Prime) (p : ℕ) :
    (a * q).factorization p = a.factorization p + (if p = q then 1 else 0) := by
  simpa using fac_mul_prime_pow ha hq (k := 1) p

lemma prime_p4N : p4N.Prime := PrimalityCert.prime_18145679437533309132469
lemma prime_p5N : p5N.Prime := PrimalityCert.prime_767028866604834801397681553
lemma prime_p6N : p6N.Prime :=
  PrimalityCert.prime_30580600452196904409276223329355584892025407195996968868775951126238056443210297

lemma ΔN_ne_zero : ΔN ≠ 0 := by
  have hp4 : 0 < p4N := prime_p4N.pos
  have hp5 : 0 < p5N := prime_p5N.pos
  have hp6 : 0 < p6N := prime_p6N.pos
  dsimp only [ΔN]
  positivity

lemma ΔN_factorization (p : ℕ) :
    ΔN.factorization p =
      (if p = 2 then 23 else 0) + (if p = 3 then 4 else 0) + (if p = 5 then 4 else 0) +
      (if p = 7 then 6 else 0) + (if p = 11 then 4 else 0) + (if p = 13 then 5 else 0) +
      (if p = 19 then 2 else 0) + (if p = 23 then 2 else 0) + (if p = 29 then 3 else 0) +
      (if p = 37 then 2 else 0) + (if p = 41 then 2 else 0) + (if p = 73 then 2 else 0) +
      (if p = 131 then 2 else 0) + (if p = 167 then 2 else 0) + (if p = 7547 then 1 else 0) +
      (if p = 632881 then 1 else 0) + (if p = 966509 then 1 else 0) +
      (if p = p4N then 1 else 0) + (if p = p5N then 1 else 0) + (if p = p6N then 1 else 0) := by
  have hp4 : 0 < p4N := prime_p4N.pos
  have hp5 : 0 < p5N := prime_p5N.pos
  dsimp only [ΔN]
  rw [fac_mul_prime (by positivity) prime_p6N,
      fac_mul_prime (by positivity) prime_p5N,
      fac_mul_prime (by positivity) prime_p4N,
      fac_mul_prime (by positivity) PrimalityCert.prime_966509,
      fac_mul_prime (by positivity) PrimalityCert.prime_632881,
      fac_mul_prime (by positivity) PrimalityCert.prime_7547,
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_mul_prime_pow (by positivity) (by norm_num),
      fac_prime_pow (by norm_num)]

def S10 : Fin 10 → ℕ := ![3, 7, 11, 19, 23, 37, 41, 73, 131, 167]

lemma S10_prime (i : Fin 10) : (S10 i).Prime := by
  fin_cases i <;> norm_num [S10]

lemma S10_dvd_ΔEZ (i : Fin 10) : ((S10 i : ℕ) : ℤ) ∣ ΔEZ := by
  fin_cases i
  · change (3 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 3 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (7 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 5 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (11 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 3 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (19 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (23 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (37 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (41 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (73 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (131 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩
  · change (167 : ℤ) ∣ ΔEZ
    refine ⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩

lemma S10_not_dvd_c4Z (i : Fin 10) : ¬ (((S10 i : ℕ) : ℤ) ∣ c4Z) := by
  fin_cases i <;> norm_num [S10, c4Z]

lemma prime_dvd_256_ΔEZ_cases {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ 256 * ΔEZ) :
    p = 5 ∨
    ((p : ℤ) ∣ ΔEZ ∧ ¬ ((p : ℤ) ∣ c4Z) ∧ Odd ((256 * ΔEZ).natAbs.factorization p)) ∨
    ∃ i : Fin 10, p = S10 i := by
  have hdN : p ∣ ΔN := by
    rw [← natAbs_256_ΔEZ]
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  have hpos : 1 ≤ ΔN.factorization p := (hp.dvd_iff_one_le_factorization ΔN_ne_zero).mp hdN
  rw [ΔN_factorization p] at hpos
  by_cases h2 : p = 2
  · subst h2; right; left
    refine ⟨⟨2 ^ 14 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  by_cases h3 : p = 3
  · exact Or.inr (Or.inr ⟨0, by simpa [S10] using h3⟩)
  by_cases h5 : p = 5
  · exact Or.inl h5
  by_cases h7 : p = 7
  · exact Or.inr (Or.inr ⟨1, by simpa [S10] using h7⟩)
  by_cases h11 : p = 11
  · exact Or.inr (Or.inr ⟨2, by simpa [S10] using h11⟩)
  by_cases h13 : p = 13
  · subst h13; right; left
    refine ⟨⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 4 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  by_cases h19 : p = 19
  · exact Or.inr (Or.inr ⟨3, by simpa [S10] using h19⟩)
  by_cases h23 : p = 23
  · exact Or.inr (Or.inr ⟨4, by simpa [S10] using h23⟩)
  by_cases h29 : p = 29
  · subst h29; right; left
    refine ⟨⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 2 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  by_cases h37 : p = 37
  · exact Or.inr (Or.inr ⟨5, by simpa [S10] using h37⟩)
  by_cases h41 : p = 41
  · exact Or.inr (Or.inr ⟨6, by simpa [S10] using h41⟩)
  by_cases h73 : p = 73
  · exact Or.inr (Or.inr ⟨7, by simpa [S10] using h73⟩)
  by_cases h131 : p = 131
  · exact Or.inr (Or.inr ⟨8, by simpa [S10] using h131⟩)
  by_cases h167 : p = 167
  · exact Or.inr (Or.inr ⟨9, by simpa [S10] using h167⟩)
  by_cases h7547 : p = 7547
  · subst h7547; right; left
    refine ⟨⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  by_cases h632881 : p = 632881
  · subst h632881; right; left
    refine ⟨⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 966509 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  by_cases h966509 : p = 966509
  · subst h966509; right; left
    refine ⟨⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * (p4N : ℤ) * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  by_cases hp4 : p = p4N
  · subst hp4; right; left
    refine ⟨⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p5N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z, p4N], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  by_cases hp5 : p = p5N
  · subst hp5; right; left
    refine ⟨⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p6N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z, p5N], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  by_cases hp6 : p = p6N
  · subst hp6; right; left
    refine ⟨⟨2 ^ 15 * 3 ^ 4 * 5 ^ 4 * 7 ^ 6 * 11 ^ 4 * 13 ^ 5 * 19 ^ 2 * 23 ^ 2 * 29 ^ 3 *
      37 ^ 2 * 41 ^ 2 * 73 ^ 2 * 131 ^ 2 * 167 ^ 2 * 7547 * 632881 * 966509 * (p4N : ℤ) * (p5N : ℤ),
      by simp only [ΔEZ]; ring⟩, by norm_num [c4Z, p6N], ?_⟩
    rw [natAbs_256_ΔEZ, ΔN_factorization]; norm_num [p4N, p5N, p6N]
  simp only [h2, h3, h5, h7, h11, h13, h19, h23, h29, h37, h41, h73, h131, h167,
    h7547, h632881, h966509, hp4, hp5, hp6, ↓reduceIte, add_zero] at hpos
  omega

/- The 10-bit local parity map `ψ` and the class-group map `φ` -/

noncomputable def qS10 (i : Fin 10) :
    (Ideal.span {((S10 i : ℕ) : ℤ)}).primesOver (𝓞 K) :=
  (even_val_above_mult_of_distinguished (S10_prime i) (S10_dvd_ΔEZ i) (S10_not_dvd_c4Z i)).choose

noncomputable def wS10 (i : Fin 10) : HeightOneSpectrum (𝓞 K) :=
  toH1 (S10_prime i) (qS10 i)

lemma even_val_above_S10 (i : Fin 10) {x y : ℚ} (h : W.Equation x y) (hy : y ≠ 0)
    (u : Kˣ) (hu : (u : K) = algebraMap ℚ K x - tK) (hnorm : Algebra.norm ℚ (u : K) = y ^ 2)
    (heven : (2 : ℤ) ∣ Multiplicative.toAdd ((wS10 i).valuationOfNeZero u))
    (w : HeightOneSpectrum (𝓞 K)) (hlo : w.asIdeal.LiesOver (Ideal.span {((S10 i : ℕ) : ℤ)})) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  let q : (Ideal.span {((S10 i : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨w.asIdeal, w.isPrime, hlo⟩
  have hq : toH1 (S10_prime i) q = w := HeightOneSpectrum.ext rfl
  rw [← hq]
  exact (even_val_above_mult_of_distinguished (S10_prime i) (S10_dvd_ΔEZ i) (S10_not_dvd_c4Z i)).choose_spec
    h hy u hu hnorm heven q

noncomputable def ψ : W.μ.range →* (Fin 10 → Multiplicative (ZMod 2)) :=
  (MonoidHom.pi fun i : Fin 10 => (wS10 i).valuationOfNeZeroMod (K := K) 2).comp W.μ.range.subtype

lemma exists_prime_liesOver (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (p : ℕ) (_ : p.Prime), w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  let v : HeightOneSpectrum ℤ := w.under ℤ
  have hv_ne : v.asIdeal ≠ ⊥ := v.ne_bot
  have hv_pr : v.asIdeal.IsPrime := v.isPrime
  let g : ℤ := Submodule.IsPrincipal.generator v.asIdeal
  have hspan : v.asIdeal = Ideal.span {g} :=
    (Submodule.IsPrincipal.span_singleton_generator v.asIdeal).symm
  have hg0 : g ≠ 0 := fun h0 => hv_ne (by rw [hspan, h0, Ideal.span_singleton_zero])
  have hgpr : Prime g := (Ideal.span_singleton_prime hg0).mp (hspan ▸ hv_pr)
  have hp : g.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hgpr
  have hspan_abs : Ideal.span {(g.natAbs : ℤ)} = v.asIdeal := by
    rw [hspan]
    rcases Int.natAbs_eq g with h | h
    · rw [← h]
    · rw [show (g.natAbs : ℤ) = -g by omega, Ideal.span_singleton_neg]
  refine ⟨g.natAbs, hp, ?_⟩
  rw [hspan_abs]
  exact Ideal.over_under ..

lemma even_val_of_mem_ker_ψ {m : W.μ.range} (hm : m ∈ ψ.ker) (u : Kˣ)
    (hu : (QuotientGroup.mk u : Units.modPow K 2) = m.1) :
    u ∈ FractionalIdeal.unitsNDivisible (𝓞 K) K 2 := by
  rw [FractionalIdeal.mem_unitsNDivisible]
  intro w
  rw [← Int.dvd_neg, ← FractionalIdeal.toAdd_valuationOfNeZero]
  rcases mem_range_μ_cases m.2 with hm1 | ⟨x, y, h, hy, u₁, hu₁, hnorm, hm₁⟩
  · rw [hm1] at hu
    obtain ⟨z, hz⟩ := (Units.modPow.mk_eq_one_iff (u := u) 2).mp hu
    rw [← hz, map_pow, toAdd_pow]
    exact ⟨Multiplicative.toAdd (w.valuationOfNeZero z), by simp [two_mul]⟩
  · rw [hm₁] at hu
    obtain ⟨z, hz⟩ := (Units.modPow.mk_eq_mk_iff (u := u₁) (v := u) 2).mp hu.symm
    suffices h1 : (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u₁) by
      rw [hz, map_mul, map_pow, toAdd_mul, toAdd_pow]
      exact dvd_add h1 ⟨Multiplicative.toAdd (w.valuationOfNeZero z), by simp [two_mul]⟩
    obtain ⟨p, hp, hlo⟩ := exists_prime_liesOver w
    by_cases hdvd : (p : ℤ) ∣ 256 * ΔEZ
    · rcases prime_dvd_256_ΔEZ_cases hp hdvd with rfl | ⟨hdΔ, hndc4, hodd⟩ | ⟨i, rfl⟩
      · exact even_val_above_5 hy hnorm w hlo
      · let q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨w.asIdeal, w.isPrime, hlo⟩
        have hq : toH1 hp q = w := HeightOneSpectrum.ext rfl
        rw [← hq]
        exact even_val_above_ramified_mult hp hdΔ hndc4 hodd h hy u₁ hu₁ hnorm q
      · have hker_i : (wS10 i).valuationOfNeZeroMod (K := K) 2 (QuotientGroup.mk u₁) = 1 := by
          have hker_all : ψ m = 1 := hm
          have hi := congrFun hker_all i
          simpa [ψ, hm₁] using hi
        have hev_i : (2 : ℤ) ∣ Multiplicative.toAdd ((wS10 i).valuationOfNeZero u₁) :=
          (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff (wS10 i) 2 u₁).mp hker_i
        exact even_val_above_S10 i h hy u₁ hu₁ hnorm hev_i w hlo
    · exact even_val_above_good_prime hdvd h u₁ hu₁ w hlo

noncomputable def projU :
    FractionalIdeal.unitsNDivisible (𝓞 K) K 2 →* Units.modPow K 2 :=
  (QuotientGroup.mk' (powMonoidHom 2 : Kˣ →* Kˣ).range).comp
    (FractionalIdeal.unitsNDivisible (𝓞 K) K 2).subtype

lemma ker_projU_le_ker_nthRootClass :
    projU.ker ≤ (FractionalIdeal.nthRootClass (𝓞 K) K 2).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  obtain ⟨w, hw⟩ := (Units.modPow.mk_eq_one_iff (u := (u : Kˣ)) 2).mp hu
  exact (FractionalIdeal.nthRootClass_eq_one_iff (𝓞 K) K (by decide) u).mpr
    ⟨1, w, by rw [map_one, one_mul]; exact hw⟩

noncomputable def toClassGroupOfNDiv : projU.range →* ClassGroup (𝓞 K) :=
  (QuotientGroup.lift _ (FractionalIdeal.nthRootClass (𝓞 K) K 2)
    ker_projU_le_ker_nthRootClass).comp
    (QuotientGroup.quotientKerEquivRange projU).symm.toMonoidHom

lemma toClassGroupOfNDiv_apply (u : FractionalIdeal.unitsNDivisible (𝓞 K) K 2) :
    toClassGroupOfNDiv ⟨QuotientGroup.mk (u : Kˣ), ⟨u, rfl⟩⟩ =
      FractionalIdeal.nthRootClass (𝓞 K) K 2 u := by
  have h : (QuotientGroup.quotientKerEquivRange projU).symm
      ⟨QuotientGroup.mk (u : Kˣ), ⟨u, rfl⟩⟩ = QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]; rfl
  rw [toClassGroupOfNDiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h,
    QuotientGroup.lift_mk']

lemma mem_range_projU_of_mem_ker_ψ (m : ψ.ker) : m.1.1 ∈ projU.range := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective m.1.1
  exact ⟨⟨u, even_val_of_mem_ker_ψ m.2 u hu⟩, hu⟩

noncomputable def φ : ψ.ker →* ClassGroup (𝓞 K) :=
  toClassGroupOfNDiv.comp
    { toFun := fun m => ⟨m.1.1, mem_range_projU_of_mem_ker_ψ m⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

lemma φ_apply_eq (m : ψ.ker) (u : Kˣ)
    (hu : (QuotientGroup.mk u : Units.modPow K 2) = m.1.1) :
    φ m = FractionalIdeal.nthRootClass (𝓞 K) K 2 ⟨u, even_val_of_mem_ker_ψ m.2 u hu⟩ := by
  let u' : FractionalIdeal.unitsNDivisible (𝓞 K) K 2 := ⟨u, even_val_of_mem_ker_ψ m.2 u hu⟩
  have hsub : (⟨m.1.1, mem_range_projU_of_mem_ker_ψ m⟩ : projU.range) =
      ⟨QuotientGroup.mk (u' : Kˣ), ⟨u', rfl⟩⟩ := Subtype.ext hu.symm
  change toClassGroupOfNDiv ⟨m.1.1, mem_range_projU_of_mem_ker_ψ m⟩ = _
  rw [hsub, toClassGroupOfNDiv_apply]

lemma φ_sq_eq_one (m : ψ.ker) : (φ m) ^ 2 = 1 := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective m.1.1
  rw [φ_apply_eq m u hu, FractionalIdeal.nthRootClass_apply, ← map_pow,
    FractionalIdeal.nthRootHom_pow, FractionalIdeal.coe_unitsNDivisibleToNDivisible]
  exact ClassGroup.mk_eq_one_iff_exists.mpr ⟨u, rfl⟩

lemma card_range_φ_le :
    Nat.card φ.range ≤ Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := by
  have := ClassGroup.fintypeOfAdmissibleOfFinite ℚ K (S := 𝓞 K) AbsoluteValue.absIsAdmissible
  have : Finite (ClassGroup (𝓞 K)) := Finite.of_fintype _
  let f : φ.range → {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := fun c =>
    ⟨c.1, by obtain ⟨m, hm⟩ := c.2; rw [← hm]; exact φ_sq_eq_one m⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun x : {c : ClassGroup (𝓞 K) // c ^ 2 = 1} => x.1) hab)
  exact Nat.card_le_card_of_injective f hf

lemma card_ker_φ_le : Finite φ.ker ∧ Nat.card φ.ker ≤ 4 := by
  let uB : (Fin (NumberField.Units.rank K) → Bool) → (𝓞 K)ˣ := fun b =>
    ∏ i, if b i then NumberField.Units.fundSystem K i else 1
  let posB : (Fin (NumberField.Units.rank K) → Bool) → (𝓞 K)ˣ := fun b =>
    if 0 < Algebra.norm ℚ (algebraMap (𝓞 K) K (uB b : 𝓞 K)) then uB b else (-1 : (𝓞 K)ˣ) * uB b
  let g : (Fin (NumberField.Units.rank K) → Bool) → Units.modPow K 2 := fun b =>
    QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) (posB b))
  have hnorm_neg_one : Algebra.norm ℚ (-1 : K) = -1 := by
    rw [show (-1 : K) = algebraMap ℚ K (-1) by simp, Algebra.norm_algebraMap, finrank_K]
    norm_num
  have hsurj : ∀ m : φ.ker, ∃ b : Fin (NumberField.Units.rank K) → Bool, g b = m.1.1.1 := by
    intro m
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective m.1.1.1
    have hnth : FractionalIdeal.nthRootClass (𝓞 K) K 2
        ⟨u, even_val_of_mem_ker_ψ m.1.2 u hu⟩ = 1 := by
      rw [← φ_apply_eq m.1 u hu]
      exact m.2
    obtain ⟨a, w, haw⟩ :=
      (FractionalIdeal.nthRootClass_eq_one_iff (𝓞 K) K (by decide) _).mp hnth
    have haw' : u = Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) a * w ^ 2 := haw.symm
    have hpos_u : 0 < Algebra.norm ℚ (u : K) := pos_norm_of_mem_range_μ m.1.1.2 u hu
    have hpos_a : 0 < Algebra.norm ℚ (algebraMap (𝓞 K) K (a : 𝓞 K)) := by
      have hmul : Algebra.norm ℚ (u : K) =
          Algebra.norm ℚ (algebraMap (𝓞 K) K (a : 𝓞 K)) * (Algebra.norm ℚ (w : K)) ^ 2 := by
        rw [haw', Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
        rfl
      have hw_pos : 0 < (Algebra.norm ℚ (w : K)) ^ 2 := sq_pos_of_ne_zero (norm_unit_ne_zero w)
      nlinarith
    obtain ⟨⟨ζ, e⟩, ha_eq, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K a
    dsimp only at ha_eq
    let b : Fin (NumberField.Units.rank K) → Bool := fun i => decide (e i % 2 = 1)
    let v : (𝓞 K)ˣ := ∏ i, (NumberField.Units.fundSystem K i) ^ (e i / 2)
    have hprod_eq : (∏ i, (NumberField.Units.fundSystem K i) ^ (e i)) = uB b * v ^ 2 := by
      rw [sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hdiv : e i = (if b i then 1 else 0) + (e i / 2 + e i / 2) := by
        dsimp only [b]
        by_cases hmod : e i % 2 = 1
        · simp only [hmod, decide_true, ↓reduceIte]; omega
        · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      conv_lhs => rw [hdiv]
      rw [zpow_add, zpow_add]
      by_cases hbi : b i = true
      · simp [hbi]
      · simp [hbi]
    have ha_decomp : a = (ζ.1 * uB b) * v ^ 2 := by
      rw [ha_eq, hprod_eq, mul_assoc]
    have hpos_ζu : 0 < Algebra.norm ℚ (algebraMap (𝓞 K) K ((ζ.1 * uB b : (𝓞 K)ˣ) : 𝓞 K)) := by
      have hv_ne : Algebra.norm ℚ (algebraMap (𝓞 K) K (v : 𝓞 K)) ≠ 0 :=
        norm_unit_ne_zero (Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) v)
      have hv_pos : 0 < (Algebra.norm ℚ (algebraMap (𝓞 K) K (v : 𝓞 K))) ^ 2 :=
        sq_pos_of_ne_zero hv_ne
      have hmul : Algebra.norm ℚ (algebraMap (𝓞 K) K (a : 𝓞 K)) =
          Algebra.norm ℚ (algebraMap (𝓞 K) K ((ζ.1 * uB b : (𝓞 K)ˣ) : 𝓞 K)) *
            (Algebra.norm ℚ (algebraMap (𝓞 K) K (v : 𝓞 K))) ^ 2 := by
        rw [ha_decomp, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, map_mul, map_pow]
      nlinarith
    have hζ : ζ.1 = 1 ∨ ζ.1 = -1 :=
      NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank
        (by rw [finrank_K]; exact ⟨1, rfl⟩) ζ
    have hposB_eq : ζ.1 * uB b = posB b := by
      rcases hζ with h1 | hm1
      · rw [h1, one_mul] at hpos_ζu ⊢
        simp [posB, hpos_ζu]
      · rw [hm1] at hpos_ζu ⊢
        have hneg_norm : Algebra.norm ℚ (algebraMap (𝓞 K) K (((-1 : (𝓞 K)ˣ) * uB b : (𝓞 K)ˣ) : 𝓞 K)) =
            -Algebra.norm ℚ (algebraMap (𝓞 K) K (uB b : 𝓞 K)) := by
          rw [Units.val_mul, map_mul, map_mul, Units.val_neg, Units.val_one, map_neg, map_one,
            hnorm_neg_one, neg_one_mul]
        have hnotpos : ¬ (0 < Algebra.norm ℚ (algebraMap (𝓞 K) K (uB b : 𝓞 K))) := by
          linarith
        simp [posB, hnotpos]
    refine ⟨b, ?_⟩
    rw [← hu]
    dsimp only [g]
    rw [Units.modPow.mk_eq_mk_iff]
    refine ⟨Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) v * w, ?_⟩
    rw [haw', ha_decomp, hposB_eq, map_mul, map_pow, mul_pow]
    group
  let pick : φ.ker → (Fin (NumberField.Units.rank K) → Bool) := fun m => (hsurj m).choose
  have hpick_inj : Function.Injective pick := by
    intro m₁ m₂ heq
    have h1 : m₁.1.1.1 = m₂.1.1.1 := by
      rw [← (hsurj m₁).choose_spec, ← (hsurj m₂).choose_spec]
      exact congrArg g heq
    exact Subtype.ext (Subtype.ext (Subtype.ext h1))
  have : Finite φ.ker := Finite.of_injective pick hpick_inj
  refine ⟨inferInstance, ?_⟩
  calc Nat.card φ.ker
      ≤ Nat.card (Fin (NumberField.Units.rank K) → Bool) :=
        Nat.card_le_card_of_injective pick hpick_inj
    _ = 2 ^ NumberField.Units.rank K := by simp
    _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) units_rank_le_two
    _ = 4 := by norm_num

private lemma card_eq_range_mul_ker {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

lemma index_le_bound :
    (nsmulAddMonoidHom (α := claudeAlpogeHowell31.Point) 2).range.index ≤
      2 ^ 12 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := by
  have := ClassGroup.fintypeOfAdmissibleOfFinite ℚ K (S := 𝓞 K) AbsoluteValue.absIsAdmissible
  have : Finite (ClassGroup (𝓞 K)) := Finite.of_fintype _
  have ⟨hfin_ker_φ, hcard_φ_ker⟩ := card_ker_φ_le
  have : Finite φ.ker := hfin_ker_φ
  have : Finite (ψ.ker ⧸ φ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  have : Finite ψ.ker := Finite.of_subgroup_quotient φ.ker
  have : Finite (W.μ.range ⧸ ψ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective ψ)
  have : Finite W.μ.range := Finite.of_subgroup_quotient ψ.ker
  rw [index_E_eq_card_range_μ]
  have hcard_ψ_range : Nat.card ψ.range ≤ 2 ^ 10 := by
    calc Nat.card ψ.range
        ≤ Nat.card (Fin 10 → Multiplicative (ZMod 2)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 2 ^ 10 := by
          rw [Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
            Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard_φ_range : Nat.card φ.range ≤ Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} :=
    card_range_φ_le
  rw [card_eq_range_mul_ker ψ, card_eq_range_mul_ker φ]
  calc Nat.card ψ.range * (Nat.card φ.range * Nat.card φ.ker)
      ≤ 2 ^ 10 * (Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} * 4) := by gcongr
    _ = 2 ^ 12 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := by ring

end LocalDescent

theorem OMA.solution :
    OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1.H2 := by
  refine ⟨Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField,
    LocalDescent.K, inferInstance, inferInstance, LocalDescent.xK,
    LocalDescent.xK_eq, LocalDescent.adjoin_xK_eq_top, LocalDescent.index_le_bound⟩
