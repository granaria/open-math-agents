import OMAReductions.R_arxiv_2211_14909_R2

-- Step arxiv-2211.14909.R2.H1: hypothesis H1 of reduction arxiv-2211.14909.R2
-- Credit: @granaria

namespace OMA.P_arxiv_2211_14909_R2_H1

open Finset OMA.S_arxiv_2211_14909

/-- A horizontal seam `(x, y)` in `S`. -/
def IsCut (S : Finset (ℤ × ℤ)) (x y : ℤ) : Prop :=
  (x, y) ∈ S ∧ (x, y + 1) ∈ S ∧
    (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧
    (∀ z ∈ S, z.2 = y + 1 → x ≤ z.1)

/-- Normalized fixed polyominoes of size `n`. -/
abbrev Poly (n : ℕ) := {S : Finset (ℤ × ℤ) // S.card = n ∧ IsPoly S}

/-- Inconstructible normalized fixed polyominoes of size `i + 1`. -/
abbrev Irred (i : ℕ) :=
  {S : Finset (ℤ × ℤ) // S.card = i + 1 ∧ IsPoly S ∧ ¬ ∃ x y : ℤ, IsCut S x y}

/-- Translation on `ℤ × ℤ`. -/
def shift (dx dy : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1 + dx, z.2 + dy)

lemma shift_injective (dx dy : ℤ) : Function.Injective (shift dx dy) := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [shift, Prod.mk.injEq] at h
  ext <;> omega

lemma shift_add (dx1 dy1 dx2 dy2 : ℤ) (z : ℤ × ℤ) :
    shift dx1 dy1 (shift dx2 dy2 z) = shift (dx1 + dx2) (dy1 + dy2) z := by
  rcases z with ⟨z1, z2⟩
  simp only [shift, Prod.mk.injEq]
  omega

lemma shift_zero (z : ℤ × ℤ) : shift 0 0 z = z := by
  rcases z with ⟨z1, z2⟩
  simp [shift]

lemma grid_adj_iff (a b : ℤ × ℤ) :
    grid.Adj a b ↔
      (a.1 = b.1 ∧ (a.2 - b.2 = 1 ∨ b.2 - a.2 = 1)) ∨
      (a.2 = b.2 ∧ (a.1 - b.1 = 1 ∨ b.1 - a.1 = 1)) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [grid, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> omega
  · intro h
    refine ⟨?_, ?_⟩
    · intro hab
      cases hab
      omega
    · rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · left; left; omega
      · right; left; omega
      · left; right; omega
      · right; right; omega

lemma grid_adj_shift (dx dy : ℤ) (a b : ℤ × ℤ) :
    grid.Adj (shift dx dy a) (shift dx dy b) ↔ grid.Adj a b := by
  simp only [shift, grid_adj_iff]
  omega

lemma induced_connected_shift (S : Finset (ℤ × ℤ)) (dx dy : ℤ)
    (hS : (grid.induce (S : Set (ℤ × ℤ))).Connected) :
    (grid.induce ((S.image (shift dx dy) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Connected := by
  have : Nonempty {x // x ∈ (S.image (shift dx dy) : Set (ℤ × ℤ))} := by
    obtain ⟨⟨v, hv⟩⟩ := hS.nonempty
    exact ⟨⟨shift dx dy v, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hv))⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨u0, hu0, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨v0, hv0, rfl⟩
  obtain ⟨p⟩ := hS ⟨u0, Finset.mem_coe.mpr hu0⟩ ⟨v0, Finset.mem_coe.mpr hv0⟩
  let f : grid.induce (S : Set (ℤ × ℤ)) →g
      grid.induce ((S.image (shift dx dy) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
    { toFun := fun x => ⟨shift dx dy x.1,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp x.2))⟩
      map_rel' := fun {a b} hab => (grid_adj_shift dx dy a.1 b.1).mpr hab }
  exact ⟨p.map f⟩

lemma isPoly_nonneg_snd {S : Finset (ℤ × ℤ)} (hS : IsPoly S) {z : ℤ × ℤ} (hz : z ∈ S) :
    0 ≤ z.2 := by
  rcases hS.2.1 z hz with h | ⟨h, _⟩ <;> omega

lemma walk_coord_bound {S : Finset (ℤ × ℤ)} {u v : ↥(S : Set (ℤ × ℤ))}
    (p : (grid.induce (S : Set (ℤ × ℤ))).Walk u v) :
    u.1.1 - p.length ≤ v.1.1 ∧ v.1.1 ≤ u.1.1 + p.length ∧
      u.1.2 - p.length ≤ v.1.2 ∧ v.1.2 ≤ u.1.2 + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep := (grid_adj_iff a.1 b.1).mp hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma poly_subset_box {S : Finset (ℤ × ℤ)} {n : ℕ} (hcard : S.card = n) (hS : IsPoly S) :
    S ⊆ (Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n) := by
  intro c hc
  obtain ⟨p0⟩ := hS.2.2 ⟨(0, 0), Finset.mem_coe.mpr hS.1⟩ ⟨c, Finset.mem_coe.mpr hc⟩
  let p := p0.bypass
  have hnodup : (p.support.map Subtype.val).Nodup :=
    p0.bypass_isPath.support_nodup.map Subtype.val_injective
  have hsub : (p.support.map Subtype.val).toFinset ⊆ S := by
    intro x hx
    rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨y, _, rfl⟩
    exact Finset.mem_coe.mp y.2
  have hlen : p.length ≤ n := by
    have h1 : p.length + 1 = (p.support.map Subtype.val).length := by
      rw [List.length_map, SimpleGraph.Walk.length_support]
    have h2 : (p.support.map Subtype.val).length = (p.support.map Subtype.val).toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    have h3 : (p.support.map Subtype.val).toFinset.card ≤ S.card := Finset.card_le_card hsub
    omega
  have hb := walk_coord_bound p
  dsimp only at hb
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

instance finite_poly (n : ℕ) : Finite (Poly n) := by
  let box : Finset (Finset (ℤ × ℤ)) :=
    ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).powerset
  refine Finite.of_injective (f := fun S : Poly n =>
      (⟨S.1, Finset.mem_powerset.mpr (poly_subset_box S.2.1 S.2.2)⟩ : {T // T ∈ box})) ?_
  intro a b h
  exact Subtype.ext (Subtype.mk.inj h)

instance finite_irred (i : ℕ) : Finite (Irred i) :=
  Finite.of_injective (f := fun S : Irred i => (⟨S.1, S.2.1, S.2.2.1⟩ : Poly (i + 1)))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-- Bottom part `{z ∈ S | z.2 ≤ y}`. -/
def loPart (S : Finset (ℤ × ℤ)) (y : ℤ) : Finset (ℤ × ℤ) :=
  S.filter (fun z => z.2 ≤ y)

/-- Top part `{z ∈ S | y + 1 ≤ z.2}`. -/
def hiPart (S : Finset (ℤ × ℤ)) (y : ℤ) : Finset (ℤ × ℤ) :=
  S.filter (fun z => y + 1 ≤ z.2)

lemma cut_crossing_unique {S : Finset (ℤ × ℤ)} {x y : ℤ} (hcut : IsCut S x y)
    {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S) (hadj : grid.Adj a b)
    (hale : a.2 ≤ y) (hbge : y + 1 ≤ b.2) :
    a = (x, y) ∧ b = (x, y + 1) := by
  have h := (grid_adj_iff a b).mp hadj
  have ha2 : a.2 = y := by omega
  have hb2 : b.2 = y + 1 := by omega
  have hab1 : a.1 = b.1 := by omega
  have ha1 : a.1 ≤ x := hcut.2.2.1 a ha ha2
  have hb1 : x ≤ b.1 := hcut.2.2.2 b hb hb2
  constructor <;> apply Prod.ext <;> omega

lemma cut_walk_split {S : Finset (ℤ × ℤ)} {x y : ℤ} (hcut : IsCut S x y)
    {w t : ↥(S : Set (ℤ × ℤ))}
    (p : (grid.induce (S : Set (ℤ × ℤ))).Walk w t) (ht : t.1 = (x, y)) :
    (∀ hw : w.1 ∈ loPart S y,
      (grid.induce (loPart S y : Set (ℤ × ℤ))).Reachable
        ⟨w.1, Finset.mem_coe.mpr hw⟩
        ⟨(x, y), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hcut.1, le_rfl⟩)⟩) ∧
    (∀ hw : w.1 ∈ hiPart S y,
      (grid.induce (hiPart S y : Set (ℤ × ℤ))).Reachable
        ⟨w.1, Finset.mem_coe.mpr hw⟩
        ⟨(x, y + 1), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hcut.2.1, le_rfl⟩)⟩) := by
  induction p with
  | nil =>
    constructor
    · intro hw
      have heq : (⟨_, Finset.mem_coe.mpr hw⟩ : ↥(loPart S y : Set (ℤ × ℤ))) =
          ⟨(x, y), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hcut.1, le_rfl⟩)⟩ :=
        Subtype.ext ht
      rw [heq]
    · intro hw
      have hge := (Finset.mem_filter.mp hw).2
      rw [ht] at hge
      dsimp at hge
      omega
  | @cons a b c hab q ih =>
    have ih' := ih ht
    constructor
    · intro ha
      have ha_le : a.1.2 ≤ y := (Finset.mem_filter.mp ha).2
      by_cases hb_le : b.1.2 ≤ y
      · have hb : b.1 ∈ loPart S y := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp b.2, hb_le⟩
        have hadj : (grid.induce (loPart S y : Set (ℤ × ℤ))).Adj
            ⟨a.1, Finset.mem_coe.mpr ha⟩ ⟨b.1, Finset.mem_coe.mpr hb⟩ := hab
        exact hadj.reachable.trans (ih'.1 hb)
      · have hcr := cut_crossing_unique hcut (Finset.mem_coe.mp a.2) (Finset.mem_coe.mp b.2)
          hab ha_le (by omega)
        have heq : (⟨a.1, Finset.mem_coe.mpr ha⟩ : ↥(loPart S y : Set (ℤ × ℤ))) =
            ⟨(x, y), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hcut.1, le_rfl⟩)⟩ :=
          Subtype.ext hcr.1
        rw [heq]
    · intro ha
      have ha_ge : y + 1 ≤ a.1.2 := (Finset.mem_filter.mp ha).2
      by_cases hb_ge : y + 1 ≤ b.1.2
      · have hb : b.1 ∈ hiPart S y := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp b.2, hb_ge⟩
        have hadj : (grid.induce (hiPart S y : Set (ℤ × ℤ))).Adj
            ⟨a.1, Finset.mem_coe.mpr ha⟩ ⟨b.1, Finset.mem_coe.mpr hb⟩ := hab
        exact hadj.reachable.trans (ih'.2 hb)
      · have hcr := cut_crossing_unique hcut (Finset.mem_coe.mp b.2) (Finset.mem_coe.mp a.2)
          hab.symm (by omega) ha_ge
        have heq : (⟨a.1, Finset.mem_coe.mpr ha⟩ : ↥(hiPart S y : Set (ℤ × ℤ))) =
            ⟨(x, y + 1), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hcut.2.1, le_rfl⟩)⟩ :=
          Subtype.ext hcr.2
        rw [heq]

lemma loPart_isPoly {S : Finset (ℤ × ℤ)} {x y : ℤ} (hS : IsPoly S) (hcut : IsCut S x y) :
    IsPoly (loPart S y) := by
  have hy0 : 0 ≤ y := isPoly_nonneg_snd hS hcut.1
  have h0 : (0, 0) ∈ loPart S y := Finset.mem_filter.mpr ⟨hS.1, hy0⟩
  refine ⟨h0, fun c hc => hS.2.1 c (Finset.mem_filter.mp hc).1, ?_⟩
  have : Nonempty ↥(loPart S y : Set (ℤ × ℤ)) := ⟨⟨(0, 0), Finset.mem_coe.mpr h0⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu : u.1 ∈ loPart S y := Finset.mem_coe.mp u.2
  have hv : v.1 ∈ loPart S y := Finset.mem_coe.mp v.2
  obtain ⟨pu⟩ := hS.2.2 ⟨u.1, Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1⟩
    ⟨(x, y), Finset.mem_coe.mpr hcut.1⟩
  obtain ⟨pv⟩ := hS.2.2 ⟨v.1, Finset.mem_coe.mpr (Finset.mem_filter.mp hv).1⟩
    ⟨(x, y), Finset.mem_coe.mpr hcut.1⟩
  exact ((cut_walk_split hcut pu rfl).1 hu).trans ((cut_walk_split hcut pv rfl).1 hv).symm

lemma hiPart_shifted_isPoly {S : Finset (ℤ × ℤ)} {x y : ℤ} (hS : IsPoly S) (hcut : IsCut S x y) :
    IsPoly ((hiPart S y).image (shift (-x) (-(y + 1)))) := by
  have hxy1 : (x, y + 1) ∈ hiPart S y := Finset.mem_filter.mpr ⟨hcut.2.1, le_rfl⟩
  have hconn_hi : (grid.induce (hiPart S y : Set (ℤ × ℤ))).Connected := by
    have : Nonempty ↥(hiPart S y : Set (ℤ × ℤ)) := ⟨⟨(x, y + 1), Finset.mem_coe.mpr hxy1⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : u.1 ∈ hiPart S y := Finset.mem_coe.mp u.2
    have hv : v.1 ∈ hiPart S y := Finset.mem_coe.mp v.2
    obtain ⟨pu⟩ := hS.2.2 ⟨u.1, Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1⟩
      ⟨(x, y), Finset.mem_coe.mpr hcut.1⟩
    obtain ⟨pv⟩ := hS.2.2 ⟨v.1, Finset.mem_coe.mpr (Finset.mem_filter.mp hv).1⟩
      ⟨(x, y), Finset.mem_coe.mpr hcut.1⟩
    exact ((cut_walk_split hcut pu rfl).2 hu).trans ((cut_walk_split hcut pv rfl).2 hv).symm
  refine ⟨?_, ?_, induced_connected_shift _ _ _ hconn_hi⟩
  · refine Finset.mem_image.mpr ⟨(x, y + 1), hxy1, ?_⟩
    simp [shift]
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    obtain ⟨hzS, hzge⟩ := Finset.mem_filter.mp hz
    by_cases hzeq : z.2 = y + 1
    · right
      have hzx : x ≤ z.1 := hcut.2.2.2 z hzS hzeq
      simp only [shift]
      omega
    · left
      simp only [shift]
      omega

/-- Maximum second coordinate of a normalized polyomino. -/
noncomputable def topMaxY (A : Finset (ℤ × ℤ)) (hA : IsPoly A) : ℤ :=
  (A.image Prod.snd).max' ⟨0, Finset.mem_image.mpr ⟨(0, 0), hA.1, rfl⟩⟩

lemma le_topMaxY {A : Finset (ℤ × ℤ)} (hA : IsPoly A) {z : ℤ × ℤ} (hz : z ∈ A) :
    z.2 ≤ topMaxY A hA :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)

lemma topMaxY_mem (A : Finset (ℤ × ℤ)) (hA : IsPoly A) :
    ∃ x, (x, topMaxY A hA) ∈ A := by
  have hmem : topMaxY A hA ∈ A.image Prod.snd := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, rfl⟩
  exact ⟨x, hxy⟩

lemma topMaxY_nonneg (A : Finset (ℤ × ℤ)) (hA : IsPoly A) : 0 ≤ topMaxY A hA :=
  le_topMaxY hA hA.1

/-- Maximum first coordinate on the top row of a normalized polyomino. -/
noncomputable def topMaxX (A : Finset (ℤ × ℤ)) (hA : IsPoly A) : ℤ :=
  ((A.filter (fun z => z.2 = topMaxY A hA)).image Prod.fst).max' (by
    obtain ⟨x, hx⟩ := topMaxY_mem A hA
    exact ⟨x, Finset.mem_image.mpr ⟨(x, topMaxY A hA), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩)

lemma topMax_mem (A : Finset (ℤ × ℤ)) (hA : IsPoly A) :
    (topMaxX A hA, topMaxY A hA) ∈ A := by
  have hmem : topMaxX A hA ∈ (A.filter (fun z => z.2 = topMaxY A hA)).image Prod.fst :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨⟨x, y⟩, hxy, hx⟩
  rcases Finset.mem_filter.mp hxy with ⟨hxyA, hy⟩
  dsimp at hx hy
  subst hx; subst hy
  exact hxyA

lemma le_topMaxX {A : Finset (ℤ × ℤ)} (hA : IsPoly A) {z : ℤ × ℤ} (hz : z ∈ A)
    (hzy : z.2 = topMaxY A hA) : z.1 ≤ topMaxX A hA :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz, hzy⟩))

lemma topMaxY_loPart {S : Finset (ℤ × ℤ)} {x y : ℤ} (hS : IsPoly S) (hcut : IsCut S x y) :
    topMaxY (loPart S y) (loPart_isPoly hS hcut) = y := by
  apply le_antisymm
  · obtain ⟨x', hx'⟩ := topMaxY_mem _ (loPart_isPoly hS hcut)
    exact (Finset.mem_filter.mp hx').2
  · exact le_topMaxY (loPart_isPoly hS hcut) (Finset.mem_filter.mpr ⟨hcut.1, le_rfl⟩)

lemma topMaxX_loPart {S : Finset (ℤ × ℤ)} {x y : ℤ} (hS : IsPoly S) (hcut : IsCut S x y) :
    topMaxX (loPart S y) (loPart_isPoly hS hcut) = x := by
  have hA := loPart_isPoly hS hcut
  have hy := topMaxY_loPart hS hcut
  apply le_antisymm
  · have hmem := topMax_mem _ hA
    rw [hy] at hmem
    exact hcut.2.2.1 _ (Finset.mem_filter.mp hmem).1 rfl
  · exact le_topMaxX hA (Finset.mem_filter.mpr ⟨hcut.1, le_rfl⟩) hy.symm

/-- Vertical concatenation of `B` onto the top-right cell of `A`. -/
noncomputable def glue (A B : Finset (ℤ × ℤ)) (hA : IsPoly A) : Finset (ℤ × ℤ) :=
  A ∪ B.image (shift (topMaxX A hA) (topMaxY A hA + 1))

lemma glue_disjoint {A B : Finset (ℤ × ℤ)} (hA : IsPoly A) (hB : IsPoly B) :
    Disjoint A (B.image (shift (topMaxX A hA) (topMaxY A hA + 1))) := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  rcases Finset.mem_image.mp hzB with ⟨w, hwB, rfl⟩
  have h1 := le_topMaxY hA hzA
  have h2 := isPoly_nonneg_snd hB hwB
  simp only [shift] at h1
  omega

lemma glue_card {A B : Finset (ℤ × ℤ)} (hA : IsPoly A) (hB : IsPoly B) :
    (glue A B hA).card = A.card + B.card := by
  unfold glue
  rw [Finset.card_union_of_disjoint (glue_disjoint hA hB),
    Finset.card_image_of_injective _ (shift_injective _ _)]

lemma glue_isPoly {A B : Finset (ℤ × ℤ)} (hA : IsPoly A) (hB : IsPoly B) :
    IsPoly (glue A B hA) := by
  set x := topMaxX A hA
  set y := topMaxY A hA
  set B' := B.image (shift x (y + 1))
  have hxyA : (x, y) ∈ A := topMax_mem A hA
  have hxy1B' : (x, y + 1) ∈ B' := Finset.mem_image.mpr ⟨(0, 0), hB.1, by simp [shift]⟩
  have hxyG : (x, y) ∈ glue A B hA := Finset.mem_union_left _ hxyA
  have hxy1G : (x, y + 1) ∈ glue A B hA := Finset.mem_union_right _ hxy1B'
  refine ⟨Finset.mem_union_left _ hA.1, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with hcA | hcB
    · exact hA.2.1 c hcA
    · rcases Finset.mem_image.mp hcB with ⟨w, hwB, rfl⟩
      left
      have h1 := isPoly_nonneg_snd hB hwB
      have h2 := topMaxY_nonneg A hA
      simp only [shift]
      omega
  · have : Nonempty ↥(glue A B hA : Set (ℤ × ℤ)) :=
      ⟨⟨(x, y), Finset.mem_coe.mpr hxyG⟩⟩
    have hconnB' := induced_connected_shift B x (y + 1) hB.2.2
    have hreach : ∀ u : ↥(glue A B hA : Set (ℤ × ℤ)),
        (grid.induce (glue A B hA : Set (ℤ × ℤ))).Reachable u
          ⟨(x, y), Finset.mem_coe.mpr hxyG⟩ := by
      intro ⟨u, hu⟩
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huA | huB'
      · obtain ⟨p⟩ := hA.2.2 ⟨u, Finset.mem_coe.mpr huA⟩ ⟨(x, y), Finset.mem_coe.mpr hxyA⟩
        let f : grid.induce (A : Set (ℤ × ℤ)) →g
            grid.induce (glue A B hA : Set (ℤ × ℤ)) :=
          { toFun := fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp z.2))⟩
            map_rel' := fun hab => hab }
        exact ⟨p.map f⟩
      · obtain ⟨p⟩ := hconnB' ⟨u, Finset.mem_coe.mpr huB'⟩ ⟨(x, y + 1), Finset.mem_coe.mpr hxy1B'⟩
        let f : grid.induce (B' : Set (ℤ × ℤ)) →g
            grid.induce (glue A B hA : Set (ℤ × ℤ)) :=
          { toFun := fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp z.2))⟩
            map_rel' := fun hab => hab }
        have hstep : (grid.induce (glue A B hA : Set (ℤ × ℤ))).Adj
            ⟨(x, y + 1), Finset.mem_coe.mpr hxy1G⟩
            ⟨(x, y), Finset.mem_coe.mpr hxyG⟩ := by
          change grid.Adj (x, y + 1) (x, y)
          exact (grid_adj_iff _ _).mpr (by dsimp; omega)
        exact SimpleGraph.Reachable.trans ⟨p.map f⟩ hstep.reachable
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

lemma glue_isCut {A B : Finset (ℤ × ℤ)} (hA : IsPoly A) (hB : IsPoly B) :
    IsCut (glue A B hA) (topMaxX A hA) (topMaxY A hA) := by
  set x := topMaxX A hA
  set y := topMaxY A hA
  refine ⟨Finset.mem_union_left _ (topMax_mem A hA),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, 0), hB.1, by simp [shift, x, y]⟩), ?_, ?_⟩
  · intro z hz hzy
    rcases Finset.mem_union.mp hz with hzA | hzB
    · exact le_topMaxX hA hzA hzy
    · rcases Finset.mem_image.mp hzB with ⟨w, hwB, rfl⟩
      have := isPoly_nonneg_snd hB hwB
      simp only [shift] at hzy
      omega
  · intro z hz hzy
    rcases Finset.mem_union.mp hz with hzA | hzB
    · have := le_topMaxY hA hzA
      omega
    · rcases Finset.mem_image.mp hzB with ⟨w, hwB, rfl⟩
      simp only [shift] at hzy ⊢
      have hw2 : w.2 = 0 := by omega
      rcases hB.2.1 w hwB with hpos | ⟨_, hw1⟩ <;> omega

lemma loPart_glue {A B : Finset (ℤ × ℤ)} (hA : IsPoly A) (hB : IsPoly B) :
    loPart (glue A B hA) (topMaxY A hA) = A := by
  ext z
  simp only [loPart, glue, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hzA | hzB, hle⟩
    · exact hzA
    · rcases Finset.mem_image.mp hzB with ⟨w, hwB, rfl⟩
      have := isPoly_nonneg_snd hB hwB
      simp only [shift] at hle
      omega
  · intro hzA
    exact ⟨Or.inl hzA, le_topMaxY hA hzA⟩

lemma hiPart_glue {A B : Finset (ℤ × ℤ)} (hA : IsPoly A) (hB : IsPoly B) :
    (hiPart (glue A B hA) (topMaxY A hA)).image
      (shift (-(topMaxX A hA)) (-(topMaxY A hA + 1))) = B := by
  set x := topMaxX A hA
  set y := topMaxY A hA
  have hhi : hiPart (glue A B hA) y = B.image (shift x (y + 1)) := by
    ext z
    simp only [hiPart, glue, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hzA | hzB, hge⟩
      · have := le_topMaxY hA hzA
        omega
      · exact hzB
    · intro hzB
      refine ⟨Or.inr hzB, ?_⟩
      rcases Finset.mem_image.mp hzB with ⟨w, hwB, rfl⟩
      have := isPoly_nonneg_snd hB hwB
      simp only [shift]
      omega
  rw [hhi, Finset.image_image]
  ext z
  simp only [Finset.mem_image, Function.comp_apply, shift_add]
  constructor
  · rintro ⟨w, hw, h⟩
    have : w = z := by
      simpa [shift_zero] using h
    rwa [← this]
  · intro hz
    refine ⟨z, hz, ?_⟩
    have h1 : -x + x = 0 := by omega
    have h2 : -(y + 1) + (y + 1) = 0 := by omega
    rw [h1, h2, shift_zero]

lemma glue_min_cut {A B : Finset (ℤ × ℤ)} (hA : IsPoly A) (hAirr : ¬ ∃ x y, IsCut A x y)
    (hB : IsPoly B) {x' y' : ℤ} (hcut : IsCut (glue A B hA) x' y') :
    topMaxY A hA ≤ y' := by
  by_contra hlt
  have hle : y' + 1 ≤ topMaxY A hA := by omega
  have hmemA : ∀ z ∈ glue A B hA, z.2 ≤ topMaxY A hA → z ∈ A := by
    intro z hz hzl
    have : z ∈ loPart (glue A B hA) (topMaxY A hA) := Finset.mem_filter.mpr ⟨hz, hzl⟩
    rwa [loPart_glue hA hB] at this
  refine hAirr ⟨x', y', ?_, ?_, ?_, ?_⟩
  · exact hmemA (x', y') hcut.1 (by dsimp; omega)
  · exact hmemA (x', y' + 1) hcut.2.1 (by dsimp; omega)
  · intro z hzA hzy
    exact hcut.2.2.1 z (Finset.mem_union_left _ hzA) hzy
  · intro z hzA hzy
    exact hcut.2.2.2 z (Finset.mem_union_left _ hzA) hzy

lemma cut_x_unique {S : Finset (ℤ × ℤ)} {x1 x2 y : ℤ}
    (h1 : IsCut S x1 y) (h2 : IsCut S x2 y) : x1 = x2 := by
  have ha : x1 ≤ x2 := h2.2.2.1 (x1, y) h1.1 rfl
  have hb : x2 ≤ x1 := h1.2.2.1 (x2, y) h2.1 rfl
  omega

/-- The minimum `y`-coordinate of a horizontal seam in `S`. -/
noncomputable def minCutY (S : Finset (ℤ × ℤ)) (h : ∃ x y, IsCut S x y) : ℤ := by
  classical
  exact ((S.image Prod.snd).filter (fun y => ∃ x, IsCut S x y)).min' (by
    rcases h with ⟨x, y, hcut⟩
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, y), hcut.1, rfl⟩, ⟨x, hcut⟩⟩⟩)

lemma minCutY_spec (S : Finset (ℤ × ℤ)) (h : ∃ x y, IsCut S x y) :
    (∃ x, IsCut S x (minCutY S h)) ∧ ∀ x' y', IsCut S x' y' → minCutY S h ≤ y' := by
  classical
  unfold minCutY
  constructor
  · exact (Finset.mem_filter.mp
      (Finset.min'_mem ((S.image Prod.snd).filter (fun y => ∃ x, IsCut S x y)) _)).2
  · intro x' y' hcut
    exact Finset.min'_le ((S.image Prod.snd).filter (fun y => ∃ x, IsCut S x y)) y'
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x', y'), hcut.1, rfl⟩, ⟨x', hcut⟩⟩)

/-- The unique `x`-coordinate at the minimum horizontal seam of `S`. -/
noncomputable def minCutX (S : Finset (ℤ × ℤ)) (h : ∃ x y, IsCut S x y) : ℤ :=
  Classical.choose (minCutY_spec S h).1

lemma minCut_isCut (S : Finset (ℤ × ℤ)) (h : ∃ x y, IsCut S x y) :
    IsCut S (minCutX S h) (minCutY S h) :=
  Classical.choose_spec (minCutY_spec S h).1

lemma loPart_minCut_irred (S : Finset (ℤ × ℤ)) (h : ∃ x y, IsCut S x y) :
    ¬ ∃ x' y', IsCut (loPart S (minCutY S h)) x' y' := by
  rintro ⟨x', y', h1, h2, h3, h4⟩
  have h1S := Finset.mem_filter.mp h1
  have h2S := Finset.mem_filter.mp h2
  have hlt : y' < minCutY S h := by dsimp at h2S; omega
  have hcutS : IsCut S x' y' := by
    refine ⟨h1S.1, h2S.1, ?_, ?_⟩
    · intro z hzS hzy
      exact h3 z (Finset.mem_filter.mpr ⟨hzS, by omega⟩) hzy
    · intro z hzS hzy
      exact h4 z (Finset.mem_filter.mpr ⟨hzS, by omega⟩) hzy
  have hle := (minCutY_spec S h).2 x' y' hcutS
  omega

lemma loPart_hiPart_card (S : Finset (ℤ × ℤ)) (y : ℤ) :
    (loPart S y).card + (hiPart S y).card = S.card := by
  have hdisj : Disjoint (loPart S y) (hiPart S y) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hunion : loPart S y ∪ hiPart S y = S := by
    ext z
    simp only [loPart, hiPart, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      by_cases h : z.2 ≤ y
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, by omega⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma glue_split_eq {S : Finset (ℤ × ℤ)} {x y : ℤ} (hS : IsPoly S) (hcut : IsCut S x y) :
    glue (loPart S y) ((hiPart S y).image (shift (-x) (-(y + 1)))) (loPart_isPoly hS hcut) = S := by
  unfold glue
  rw [topMaxX_loPart hS hcut, topMaxY_loPart hS hcut, Finset.image_image]
  have himg : (hiPart S y).image (shift x (y + 1) ∘ shift (-x) (-(y + 1))) = hiPart S y := by
    ext z
    simp only [Finset.mem_image, Function.comp_apply, shift_add]
    have h1 : x + -x = 0 := by omega
    have h2 : (y + 1) + -(y + 1) = 0 := by omega
    rw [h1, h2]
    simp [shift_zero]
  rw [himg]
  ext z
  simp only [loPart, hiPart, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hz
    by_cases h : z.2 ≤ y
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, by omega⟩

private lemma sigma_ext_aux {n : ℕ} {i j : Fin n}
    {a1 : Irred i.1} {b1 : Poly (n - i.1)}
    {a2 : Irred j.1} {b2 : Poly (n - j.1)}
    (hij : i = j) (ha : a1.1 = a2.1) (hb : b1.1 = b2.1) :
    (⟨i, a1, b1⟩ : Σ k : Fin n, Irred k.1 × Poly (n - k.1)) = ⟨j, a2, b2⟩ := by
  subst hij
  exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

/-- Bijection between `Poly (n + 1)` and `Irred n ⊕ Σ i : Fin n, Irred i × Poly (n - i)`. -/
noncomputable def polyDecomp (n : ℕ) :
    Poly (n + 1) ≃ Irred n ⊕ Σ i : Fin n, Irred i.1 × Poly (n - i.1) := by
  classical
  refine
    { toFun := fun S =>
        if h : ∃ x y, IsCut S.1 x y then
          let y := minCutY S.1 h
          let x := minCutX S.1 h
          let hcut := minCut_isCut S.1 h
          let A := loPart S.1 y
          let B := (hiPart S.1 y).image (shift (-x) (-(y + 1)))
          have hA_pos : 0 < A.card := Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hcut.1, le_rfl⟩⟩
          have hB_pos : 0 < (hiPart S.1 y).card :=
            Finset.card_pos.mpr ⟨(x, y + 1), Finset.mem_filter.mpr ⟨hcut.2.1, le_rfl⟩⟩
          have hsum : A.card + (hiPart S.1 y).card = n + 1 :=
            (loPart_hiPart_card S.1 y).trans S.2.1
          have hi : A.card - 1 < n := by omega
          Sum.inr ⟨⟨A.card - 1, hi⟩,
            ⟨A, by dsimp only; omega, loPart_isPoly S.2.2 hcut, loPart_minCut_irred S.1 h⟩,
            ⟨B, by dsimp only; rw [Finset.card_image_of_injective _ (shift_injective _ _)]; omega,
              hiPart_shifted_isPoly S.2.2 hcut⟩⟩
        else
          Sum.inl ⟨S.1, S.2.1, S.2.2, h⟩
      invFun := fun
        | Sum.inl S => ⟨S.1, S.2.1, S.2.2.1⟩
        | Sum.inr ⟨i, A, B⟩ =>
          ⟨glue A.1 B.1 A.2.2.1,
            by rw [glue_card A.2.2.1 B.2.2, A.2.1, B.2.1]; have := i.isLt; omega,
            glue_isPoly A.2.2.1 B.2.2⟩
      left_inv := fun S => by
        by_cases h : ∃ x y, IsCut S.1 x y
        · simp only [dif_pos h]
          exact Subtype.ext (glue_split_eq S.2.2 (minCut_isCut S.1 h))
        · simp only [dif_neg h]
      right_inv := fun z => by
        rcases z with S | ⟨⟨i, hi⟩, ⟨A, hAcard, hApoly, hAirr⟩, ⟨B, hBcard, hBpoly⟩⟩
        · simp only [dif_neg S.2.2.2]
        · have hcut : IsCut (glue A B hApoly) (topMaxX A hApoly) (topMaxY A hApoly) :=
            glue_isCut hApoly hBpoly
          have hex : ∃ x y, IsCut (glue A B hApoly) x y := ⟨_, _, hcut⟩
          simp only [dif_pos hex]
          have hy : minCutY (glue A B hApoly) hex = topMaxY A hApoly :=
            le_antisymm ((minCutY_spec _ hex).2 _ _ hcut)
              (glue_min_cut hApoly hAirr hBpoly (minCut_isCut _ hex))
          have hx : minCutX (glue A B hApoly) hex = topMaxX A hApoly := by
            have hc1 := minCut_isCut (glue A B hApoly) hex
            rw [hy] at hc1
            exact cut_x_unique hc1 hcut
          have hlo : loPart (glue A B hApoly) (minCutY (glue A B hApoly) hex) = A := by
            rw [hy]
            exact loPart_glue hApoly hBpoly
          have hhi : (hiPart (glue A B hApoly) (minCutY (glue A B hApoly) hex)).image
              (shift (-(minCutX (glue A B hApoly) hex))
                (-(minCutY (glue A B hApoly) hex + 1))) = B := by
            rw [hx, hy]
            exact hiPart_glue hApoly hBpoly
          have hi_eq : (loPart (glue A B hApoly) (minCutY (glue A B hApoly) hex)).card - 1 = i := by
            dsimp only at hAcard
            rw [hlo, hAcard]
            omega
          exact congrArg Sum.inr (sigma_ext_aux (Fin.ext hi_eq) hlo hhi) }

lemma poly_recurrence_nat (n : ℕ) :
    P (n + 1) = (∑ i ∈ Finset.range n, Nat.card (Irred i) * P (n - i)) + Nat.card (Irred n) := by
  have : Fintype (Poly (n + 1)) := Fintype.ofFinite _
  have : Fintype (Irred n) := Fintype.ofFinite _
  have : ∀ i : Fin n, Fintype (Irred i.1) := fun _ => Fintype.ofFinite _
  have : ∀ i : Fin n, Fintype (Poly (n - i.1)) := fun _ => Fintype.ofFinite _
  have h1 : P (n + 1) = Fintype.card (Poly (n + 1)) := Nat.card_eq_fintype_card
  rw [h1, Fintype.card_congr (polyDecomp n), Fintype.card_sum, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, Nat.card_prod]
  rw [add_comm (Nat.card (Irred n))]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => Nat.card (Irred i) * P (n - i)) n

end OMA.P_arxiv_2211_14909_R2_H1

theorem OMA.solution : OMA.R_arxiv_2211_14909_R2.H1 := by
  intro n
  have hnat := OMA.P_arxiv_2211_14909_R2_H1.poly_recurrence_nat n
  have hcast : (OMA.S_arxiv_2211_14909.P (n + 1) : ℤ) =
      (∑ i ∈ Finset.range n,
        (Nat.card (OMA.P_arxiv_2211_14909_R2_H1.Irred i) : ℤ) *
          (OMA.S_arxiv_2211_14909.P (n - i) : ℤ)) +
      (Nat.card (OMA.P_arxiv_2211_14909_R2_H1.Irred n) : ℤ) := by
    exact_mod_cast hnat
  dsimp only [OMA.R_arxiv_2211_14909_R2.H1]
  rw [Finset.sum_range_succ, Nat.sub_self, if_neg (Nat.succ_ne_zero n), if_pos rfl, mul_one,
    hcast]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < n := Finset.mem_range.mp hi
  rw [if_neg (by omega)]
  rfl
