import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R3
import Mathlib

-- Step hartsfield-ringel-antimagic-conjecture.R3.H1
-- Credit: @granaria
-- Based on the spanning tree method of Zelealem B. Yilma in
-- [Antimagic Properties of Graphs with Large Maximum Degree](https://www.math.cmu.edu/~zyilma/docs/AntimagicGraphs.pdf).

open Finset SimpleGraph OMA.S_hartsfield_ringel_antimagic_conjecture

namespace HR

variable {α : Type} {S : Finset α} {f : α → ℕ}

def rk (S : Finset α) (f : α → ℕ) (u : α) := (S.filter fun v => f v < f u).card + 1

lemma rklt {a b : α} (ha : a ∈ S) (h : f a < f b) : rk S f a < rk S f b := by
  apply Nat.succ_lt_succ
  apply card_lt_card
  refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 h⟩, ?_⟩
  intro e
  exact lt_irrefl _ (mem_filter.mp (e (mem_filter.mpr ⟨ha,h⟩))).2

lemma rkbound {u : α} (h : u ∈ S) (f : α → ℕ) : 1 ≤ rk S f u ∧ rk S f u ≤ S.card := by
  refine ⟨Nat.succ_pos _,card_lt_card ⟨filter_subset _ _,fun e => ?_⟩⟩
  exact lt_irrefl _ (mem_filter.mp (e h)).2

lemma rkinj (h : Set.InjOn f S) : Set.InjOn (rk S f) S := by
  intro x hx y hy he
  rcases lt_trichotomy (f x) (f y) with l|l|l
  · exact ((rklt hx l).ne he).elim
  · exact h hx hy l
  · exact ((rklt hy l).ne he.symm).elim

def cnt (C : Finset α) (l : α → ℕ) (a : ℕ) := (C.filter fun x => a ≤ l x).card

lemma antiCnt (C : Finset α) (l : α → ℕ) : Antitone (cnt C l) := by
  intro a b h
  exact card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,h.trans (mem_filter.mp hx).2⟩)

-- The first feasible position attains the exact weight because moving
-- past one leaf changes the count by one and cannot cross a block boundary.
lemma cut (C : Finset α) (l : α → ℕ) (hl : Set.InjOn l C)
    (b B : ℕ) (hB : 0 < B) (gap : ∀ x ∈ C, ∀ k, l x + 1 ≠ B * k) :
    ∃ g : ℕ → ℕ, Antitone g ∧ ∀ z,
      let w := b + cnt C l z + cnt C l (g z)
      B * w ≤ g z ∧ g z < B * (w+1) := by
  have ex (z : ℕ) : ∃ a, B * (b + cnt C l z + cnt C l a) ≤ a := by
    refine ⟨B * (b + cnt C l z + C.card), Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)⟩
    exact card_filter_le _ _
  refine ⟨fun z => Nat.find (ex z), ?_, fun z => ⟨Nat.find_spec (ex z),?_⟩⟩
  · intro a d h
    apply Nat.find_min'
    exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_left (antiCnt C l h) _) _)) (Nat.find_spec (ex a))
  · dsimp
    generalize he : Nat.find (ex z) = a
    cases a with
    | zero => exact Nat.mul_pos hB (by omega)
    | succ a =>
      have hp := Nat.find_min (ex z) (m := a) (by omega)
      by_cases h : ∃ x ∈ C, l x = a
      · obtain ⟨x,hx,rfl⟩ := h
        have e : cnt C l (l x) ≤ cnt C l (l x + 1) + 1 := by
          classical
          exact le_trans (card_le_card (t := insert x (C.filter fun y => l x+1 ≤ l y)) (by
            intro y hy
            obtain ⟨hy,le⟩ := mem_filter.mp hy
            by_cases ey : y = x
            · exact mem_insert.mpr (.inl ey)
            · have hn := mt (hl (show y ∈ C from hy) hx) ey
              exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hy,by omega⟩)))) (card_insert_le _ _)
        have u := Nat.mul_le_mul_left B (show b + cnt C l z + cnt C l (l x) ≤
          b + cnt C l z + cnt C l (l x + 1) + 1 by omega)
        exact lt_of_le_of_ne (by omega) (gap x hx _)
      · have e : cnt C l a = cnt C l (a+1) := by
          unfold cnt
          congr 1
          ext x
          simp only [mem_filter]
          have := fun hx : x ∈ C => fun he : l x = a => h ⟨x,hx,he⟩
          grind
        rw [e] at hp
        rw [Nat.mul_add _ _ 1, mul_one]
        omega

lemma fixed {g h : ℕ → ℕ} (a : Antitone g) (b : Antitone h) :
    ∃ i j, g j = i ∧ h i = j := by
  have ex : ∃ i, g (h i) ≤ i := ⟨g 0,a (Nat.zero_le _)⟩
  let i := Nat.find ex
  have hi : g (h i) ≤ i := Nat.find_spec ex
  exact ⟨i,h i,le_antisymm hi (Nat.find_min' ex (a (b hi))),rfl⟩

variable {n : ℕ}
abbrev V (n : ℕ) := Fin n

def cost (p r : V n → ℕ) (t : ℕ) (K : V n → Finset (V n)) (x : V n) :=
  p x + ∑ a ∈ K x, (t + r a)

-- Each support chooses its position in response to the other.
-- The composition of the two decreasing responses has a fixed point.
set_option maxHeartbeats 1600000 in
lemma allocate (A : Finset (V n)) (y z : V n) (hy : y ∈ A) (hz : z ∈ A) (hne : y ≠ z)
    (K : V n → Finset (V n)) (hk : ∀ u v, v ∈ K u →
      (u = y ∨ u = z) ∧ v ∈ A ∧ v ≠ y ∧ v ≠ z) (p : V n → ℕ) (t : ℕ) :
    ∃ r : V n → ℕ, Set.InjOn r A ∧ (∀ u ∈ A, 1 ≤ r u ∧ r u ≤ A.card) ∧
      ∀ u ∈ A, ∀ v ∈ A, r u < r v → cost p r t K u ≤ cost p r t K v := by
  let L := (A.erase y).erase z
  have lm (x) : x ∈ L ↔ x ≠ z ∧ x ≠ y ∧ x ∈ A := by simp [L]
  have sub (u) : K u ⊆ L := by
    intro x h
    obtain ⟨_,a,b,c⟩ := hk u x h
    exact (lm x).mpr ⟨c,b,a⟩
  let B := n+1
  let l (u : V n) := B*p u + u.val
  have bl (u : V n) : B*p u ≤ l u ∧ l u + 1 < B*(p u+1) := by
    unfold l
    rw [Nat.mul_add, mul_one]
    dsimp [B]
    omega
  have mono {a b : ℕ} (h : a < b) : B*(a+1) ≤ B*b := Nat.mul_le_mul_left _ h
  have li : Function.Injective l := by
    intro u v e
    have := bl u
    have := bl v
    rcases lt_trichotomy (p u) (p v) with h|h|h
    · have := mono h
      omega
    · unfold l at e
      rw [h] at e
      exact Fin.ext (by omega)
    · have := mono h
      omega
  let b (u) := p u + ∑ x ∈ K u, (t + rk L l x)
  have ex (u) := cut (K u) l li.injOn (b u) B (by unfold B; omega) (by
    intro x hx k
    have := bl x
    rcases le_or_gt k (p x) with h|h
    · have := Nat.mul_le_mul_left B h
      omega
    · have := mono h
      omega)
  obtain ⟨g,ga,gs⟩ := ex y
  obtain ⟨h,ha,hs⟩ := ex z
  obtain ⟨i,j,ge,he⟩ := fixed ga ha
  have gi := gs j
  have hj := hs i
  rw [ge] at gi
  rw [he] at hj
  let F (u) := if u = y then 3*i else if u = z then 3*j+1 else 3*l u+2
  have fy : F y = 3*i := if_pos rfl
  have fz : F z = 3*j+1 := by simp [F,Ne.symm hne]
  have fl (x) (hx : x ∈ L) : F x = 3*l x+2 := by
    obtain ⟨a,b,_⟩ := (lm x).mp hx
    simp [F,a,b]
  have fi : Function.Injective F := by
    intro u v e
    unfold F at e
    split_ifs at e <;> first | grind | (apply li; omega)
  let r := rk A F
  have rl (x) (hx : x ∈ L) :
      r x = rk L l x + (if i ≤ l x then 1 else 0) + (if j ≤ l x then 1 else 0) := by
    have al : A = insert y (insert z L) := by
      ext w
      simp only [mem_insert,lm]
      grind
    have ny : y ∉ insert z L := by simp [lm,hne]
    have nz : z ∉ L := by simp [lm]
    have fe : L.filter (fun v => F v < F x) = L.filter (fun v => l v < l x) := by
      ext v
      simp only [mem_filter]
      by_cases hv : v ∈ L
      · simp only [hv,true_and,fl v hv,fl x hx]
        omega
      · simp [hv]
    unfold r rk
    rw [al,filter_insert,filter_insert,fe,fy,fz,fl x hx]
    have n1 : y ∉ L.filter (fun v => l v < l x) := by simp [lm]
    have n2 : z ∉ L.filter (fun v => l v < l x) := by simp [lm]
    split_ifs <;> simp [n1,n2,hne] <;> omega
  have ce (u) : cost p r t K u = b u + cnt (K u) l i + cnt (K u) l j := by
    unfold cost b cnt
    have co (a) : (filter (fun x => a ≤ l x) (K u)).card =
        ∑ x ∈ K u, if a ≤ l x then 1 else 0 := by rw [← sum_filter]; simp
    rw [co, co]
    simp only [add_assoc, ← sum_add_distrib]
    apply congrArg (p u + ·)
    apply sum_congr rfl
    intro x hx
    rw [rl x (sub u hx)]
    omega
  have win (u) (hu : u ∈ A) :
      3*(B*cost p r t K u) ≤ F u ∧ F u < 3*(B*(cost p r t K u+1)) := by
    by_cases ey : u = y
    · subst u
      rw [fy,ce,add_right_comm (b y)]
      dsimp at gi
      omega
    by_cases ez : u = z
    · subst u
      rw [fz,ce]
      dsimp at hj
      omega
    have e : K u = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      ((hk u x hx).1.resolve_left ey) |> ez
    rw [fl u ((lm u).mpr ⟨ez,ey,hu⟩)]
    simp only [cost,e,sum_empty,add_zero]
    have := bl u
    omega
  refine ⟨r,rkinj fi.injOn,fun u hu => rkbound hu F,?_⟩
  intro u hu v hv e
  by_contra! h
  have := mono h
  have := win u hu
  have := win v hv
  exact (rklt hv (show F v < F u by omega)).not_ge e.le

lemma interval {α : Type} {S : Finset α} {r : α → ℕ} (hi : Set.InjOn r S)
    (hb : ∀ u ∈ S, 1 ≤ r u ∧ r u ≤ S.card) : S.image r = Icc 1 S.card := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun x hx => mem_Icc.mpr (hb x hx)
  rw [card_image_of_injOn hi,Nat.card_Icc]
  omega

lemma total {α : Type} {S : Finset α} {r : α → ℕ} (hi : Set.InjOn r S)
    (hb : ∀ u ∈ S, 1 ≤ r u ∧ r u ≤ S.card) :
    (∑ u ∈ S, r u)*2 = S.card*(S.card+1) := by
  have e : S.image r = Ico 1 (S.card+1) := by
    rw [interval hi hb]
    ext x
    simp
  change (∑ u ∈ S, id (r u))*2 = _
  rw [← sum_image hi,e,sum_Ico_eq_sum_range]
  simp only [id_eq,Nat.add_sub_cancel]
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_range,add_mul,sum_range_id_mul_two]
  cases S.card <;> simp
  ring

lemma single (d k a b u : ℕ) (hd : 4 ≤ d) (hk : k ≤ 2)
    (ha : a ≤ d+k) (hb : b ≤ d+k) (hu : u ≤ d+k)
    (hkp : 0 < k) (hw : k < 2 → b = 0) (hn : a ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (he : (d+k)*(d+k+1) ≤ 2*(a+b+u+a)) :
    d = 4 ∧ k = 2 ∧ 4 ≤ a ∧ 4 ≤ b ∧ 4 ≤ u := by
  by_cases h : k < 2
  · have := hw h
    have : a + b + u + a < 3*(d+k) := by omega
    have : k = 1 ∨ k = 0 := by omega
    rcases this with e|e <;> subst k
    · nlinarith [Nat.mul_le_mul hd hd]
    · omega
  have : k = 2 := by omega
  subst k
  have : d ≤ 4 := by
    by_contra! h
    have : a+b+u+a < 4*(d+2) := by omega
    nlinarith
  have : d = 4 := by omega
  subst d
  norm_num at he
  omega

lemma double (d a b u : ℕ) (hd : 4 ≤ d) (hu : u ≤ d+2)
    (ha : a < u) (hb : b < u) (hn : a ≠ b)
    (he : (d+2)*(d+3) ≤ 2*(a+b+u+a+b)) :
    d ≤ 5 ∧ u = d+2 ∧ (a = d+1 ∨ b = d+1) := by
  have : d ≤ 5 := by
    by_contra! h
    have : a+b+u+a+b+6 ≤ 5*(d+2) := by omega
    nlinarith [Nat.mul_le_mul h h]
  interval_cases d <;> norm_num at he <;> omega

set_option maxHeartbeats 2400000 in
lemma center (A W : Finset (V n)) (d t : ℕ) (p r : V n → ℕ) (K : V n → Finset (V n))
    (hd : 4 ≤ d) (hk : W.card ≤ 2) (hc : A.card = d + W.card) (sub : W ⊆ A)
    (hi : Set.InjOn r A) (hr : ∀ u ∈ A, 1 ≤ r u ∧ r u ≤ A.card)
    (ho : ∀ u ∈ A, ∀ v ∈ A, r u < r v → cost p r t K u ≤ cost p r t K v)
    (ks : ∀ u, K u ⊆ W) (ke : ∀ u ∈ W, K u = ∅)
    (unique : ∀ a u v, a ∈ K u → a ∈ K v → u = v)
    (par : ∀ a ∈ W, ∃ u ∈ A, a ∈ K u)
    (hp : ∀ u ∈ A, p u + (1+(K u).card)*t ≤ d*t)
    (small : d = 4 → W.card = 2 → ∃ a ∈ W, p a ≤ t+3)
    (both : ∀ u ∈ A, ∀ a b, a ≠ b → K u = {a,b} →
      p a ≤ 1 ∧ p b ≤ 1 ∧ ((∃ v ∈ A, v ≠ u ∧ p a < p v ∧ p b < p v) ∨ t = 0 ∨
      (t = 1 ∧ p u = 0 ∧ p a = 1 ∧ p b = 1 ∧ ∀ v ∈ A, v ≠ u → v ≠ a → v ≠ b → p v = 0))) :
    ∀ u ∈ A, (d*t + ∑ v ∈ A, r v) ≠
      (∑ v ∈ W, r v) + (cost p r t K u + (t+r u)) := by
  intro u hu eq
  have tr := total hi hr
  rw [hc] at tr
  have bu := hr u hu
  have pu := hp u hu
  have ord (x) (hx : x ∈ A) (y) (hy : y ∈ A) (h : cost p r t K x < cost p r t K y) :
      r x < r y := by
    rcases lt_trichotomy (r x) (r y) with l|l|l
    · exact l
    · exact (h.ne (congrArg _ (hi hx hy l))).elim
    · exact (h.not_ge (ho y hy x hx l)).elim
  have leaf (a) (ha : a ∈ W) : cost p r t K a = p a := by simp [cost,ke a ha]
  have low (v) : p v ≤ cost p r t K v := Nat.le_add_right _ _
  have aux (a) (ha : a ∈ K u) : r u ≠ r a := by
    intro e
    have := hi hu (sub (ks u ha)) e
    subst a
    have := ke u (ks u ha)
    simp [this] at ha
  have ku := card_le_card (ks u)
  rcases Nat.eq_zero_or_pos (K u).card with h|h
  · have e := card_eq_zero.mp h
    simp [cost,e] at eq pu
    have ub := sum_le_card_nsmul W r A.card fun x hx => (hr x (sub hx)).2
    rw [smul_eq_mul,hc] at ub
    change (∑ v ∈ W, r v) ≤ W.card*(d+W.card) at ub
    have lim : (d+W.card)*(d+W.card+1) ≤ 2*(W.card*(d+W.card)+(d+W.card)) := by omega
    have m := Nat.mul_lt_mul_of_pos_left (show 2*(W.card+1) < d+W.card+1 by omega) (show 0 < d+W.card by omega)
    nlinarith only [lim,m]
  by_cases one : (K u).card = 1
  · obtain ⟨a,ae⟩ := card_eq_one.mp one
    have ak : a ∈ K u := ae.symm ▸ mem_singleton_self _
    have aw := ks u ak
    have ba := hr a (sub aw)
    have ua := aux a ak
    simp [ae,cost,two_mul] at eq pu
    have ex : ∃ b, (∑ v ∈ W, r v) = r a+b ∧ b ≤ A.card ∧
        (W.card < 2 → b = 0) ∧ r a ≠ b ∧ r u ≠ b ∧ ∀ v ∈ W, r v = r a ∨ r v = b := by
      by_cases hw : W.card = 2
      · obtain ⟨v,hv,ne⟩ := exists_mem_ne (s := W) (by omega) a
        have ew : W = {v,a} := (eq_of_subset_of_card_le (show ({v,a} : Finset _) ⊆ W by intro j hj; simp at hj; grind)
          (by simp [ne,hw])).symm
        have uv : u ≠ v := by
          rintro rfl
          simp [ke _ hv] at ak
        refine ⟨r v,by rw [ew]; simp [ne,add_comm],(hr v (sub hv)).2,by omega,
          fun e => ne (hi (sub hv) (sub aw) e.symm),fun e => uv (hi hu (sub hv) e),?_⟩
        simp [ew]
      · have ew : W = {a} := eq_of_subset_of_card_le (fun x hx =>
          mem_singleton.mpr (card_le_one.mp (by omega : W.card ≤ 1) x hx a aw)) (by rw [card_singleton]; omega)
        exact ⟨0,by simp [ew],by omega,by omega,by omega,by omega,by simp [ew]⟩
    obtain ⟨b,be,bb,bz,ab,ub,vals⟩ := ex
    obtain ⟨df,wf,ra,rb,ru⟩ := single d W.card (r a) b (r u) hd hk (by omega) (by omega)
      (by omega) (by omega) bz ab ua ub (by omega)
    obtain ⟨x,hx,xp⟩ := small df wf
    obtain ⟨q,hq,nq⟩ := exists_mem_ne (s := W) (by omega) a
    obtain ⟨v,hv,qv⟩ := par q hq
    have vu : v ≠ u := by rintro rfl; simp [ae,nq] at qv
    have vw : v ∉ W := fun hh => by simp [ke v hh] at qv
    have vq : t+r q ≤ cost p r t K v := le_trans
      (single_le_sum (f := fun j => t+r j) (fun _ _ => Nat.zero_le _) qv) (Nat.le_add_left _ _)
    have rq := vals q hq
    have rx := vals x hx
    have xv := ord x (sub hx) v hv (by rw [leaf x hx]; omega)
    have vv := hr v hv
    have va := mt (hi hv (sub aw)) (show v ≠ a by grind)
    have vq' := mt (hi hv (sub hq)) (show v ≠ q by grind)
    have aq := mt (hi (sub hq) (sub aw)) nq
    have vu' := mt (hi hv hu) vu
    omega
  have two : (K u).card = 2 := by omega
  obtain ⟨a,b,ab,ae⟩ := card_eq_two.mp two
  have ew : W = {a,b} := (eq_of_subset_of_card_le (ks u) (by omega)).symm.trans ae
  have aw : a ∈ W := by simp [ew]
  have bw : b ∈ W := by simp [ew]
  have wa : W.card = 2 := by simp [ew,ab]
  obtain ⟨pa,pb,alt⟩ := both u hu a b ab ae
  have ba := hr a (sub aw)
  have bb := hr b (sub bw)
  have rab := mt (hi (sub aw) (sub bw)) ab
  have cu : cost p r t K u = p u + (t+r a+(t+r b)) := by simp [cost,ae,ab]
  have au := ord a (sub aw) u hu (by rw [leaf a aw,cu]; omega)
  have bu' := ord b (sub bw) u hu (by rw [leaf b bw,cu]; omega)
  rw [wa,show d+2+1=d+3 by omega] at tr
  rw [ew,cu,sum_insert (by simp [ab]),sum_singleton] at eq
  rw [two] at pu
  norm_num at pu
  obtain ⟨ds,ur,top⟩ := double d (r a) (r b) (r u) hd (by omega) au bu' rab (by omega)
  rcases alt with ⟨v,hv,vu,pva,pvb⟩|zt|⟨ot,up,ap,bp,rest⟩
  · have av := ord a (sub aw) v hv (by rw [leaf a aw]; have := low v; omega)
    have bv := ord b (sub bw) v hv (by rw [leaf b bw]; have := low v; omega)
    have := mt (hi hv hu) vu
    have := hr v hv
    omega
  · subst t
    simp at eq pu
    interval_cases d <;> norm_num at tr <;> omega
  · obtain ⟨v,hv,vr⟩ := mem_image.mp (show d ∈ A.image r by
      rw [interval hi hr]; exact mem_Icc.mpr ⟨by omega,by omega⟩)
    have vu : v ≠ u := by rintro rfl; omega
    by_cases av : v = a ∨ v = b
    · rcases av with rfl|rfl <;> subst t <;> simp at eq <;> interval_cases d <;>
        norm_num at tr <;> omega
    have pv := rest v hv vu (by tauto) (by tauto)
    have vw : v ∉ W := by simp [ew]; tauto
    have kv : K v = ∅ := by
      by_contra hn
      obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hn
      have jw := ks v hj
      exact vu (unique j v u hj (by rw [ae,← ew]; exact jw))
    have cv : cost p r t K v = 0 := by simp [cost,pv,kv]
    have := ord v hv a (sub aw) (by rw [cv,leaf a aw,ap]; omega)
    have := ord v hv b (sub bw) (by rw [cv,leaf b bw,bp]; omega)
    omega

variable (G : SimpleGraph (V n)) [DecidableRel G.Adj]

lemma priority (R : Finset (Sym2 (V n))) (c : V n) :
    ∃ l : Sym2 (V n) → ℕ, Set.InjOn l R ∧ (∀ e ∈ R, 1 ≤ l e ∧ l e ≤ R.card) ∧
      ∀ e ∈ R, c ∈ e → l e ≤ (R.filter (fun j => c ∈ j)).card := by
  let q := Fintype.equivFin (Sym2 (V n))
  let f (e) := (q e).val + if c ∈ e then 0 else Fintype.card (Sym2 (V n))
  have i : Function.Injective f := by
    intro a b h
    apply q.injective
    apply Fin.ext
    unfold f at h
    split_ifs at h <;> omega
  refine ⟨rk R f,rkinj i.injOn,fun e he => rkbound he f,?_⟩
  intro e he ce
  refine card_lt_card ⟨?_,fun h => lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨he,ce⟩))).2⟩
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨a,?_⟩
  unfold f at b
  split_ifs at b <;> first | assumption | contradiction | omega

lemma chooseParents (S W : Finset (V n)) (hs : 2 ≤ S.card) (hw : W.card ≤ 2)
    (adj : ∀ a ∈ W, ∃ y ∈ S, G.Adj a y) :
    ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ ∃ P : V n → V n,
      (∀ a ∈ W, G.Adj a (P a) ∧ (P a = y ∨ P a = z)) ∧
      ∀ a ∈ W, ∀ b ∈ W, a ≠ b → P a = P b → ∀ v ∈ S, G.Adj a v → v = P a := by
  by_cases h : W.card = 2
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp h
    by_cases m : ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ G.Adj a y ∧ G.Adj b z
    · obtain ⟨y,hy,z,hz,yz,ay,bz⟩ := m
      refine ⟨y,hy,z,hz,yz,fun x => if x = a then y else z,?_,?_⟩ <;>
        simp only [mem_insert,mem_singleton] <;> grind
    obtain ⟨y,hy,ay⟩ := adj a (by simp)
    obtain ⟨w,hw,bw⟩ := adj b (by simp)
    obtain ⟨z,hz,zy⟩ := exists_mem_ne hs y
    have e : y = w := by by_contra e; exact m ⟨y,hy,w,hw,e,ay,bw⟩
    subst w
    refine ⟨y,hy,z,hz,zy.symm,fun _ => y,?_,?_⟩
    · simp only [mem_insert,mem_singleton]; grind
    intro u hu v hv uv _ j hj uj
    by_contra ne
    rcases mem_insert.mp hu with rfl|e
    · exact m ⟨j,hj,y,hy,ne,uj,bw⟩
    rw [mem_singleton.mp e] at uj
    exact m ⟨y,hy,j,hj,Ne.symm ne,ay,uj⟩
  obtain ⟨y,hy,a⟩ : ∃ y ∈ S, ∀ a ∈ W, G.Adj a y := by
    by_cases e : W.Nonempty
    · obtain ⟨u,hu⟩ := e
      obtain ⟨y,hy,uy⟩ := adj u hu
      exact ⟨y,hy,fun v hv => (card_le_one.mp (by omega : W.card ≤ 1) u hu v hv) ▸ uy⟩
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < S.card)
    exact ⟨y,hy,fun u hu => (e ⟨u,hu⟩).elim⟩
  obtain ⟨z,hz,zy⟩ := exists_mem_ne hs y
  exact ⟨y,hy,z,hz,zy.symm,fun _ => y,fun v hv => ⟨a v hv,.inl rfl⟩,
    fun u hu v hv uv => (uv (card_le_one.mp (by omega : W.card ≤ 1) u hu v hv)).elim⟩

lemma make (L : Sym2 (V n) → ℕ) (bij : Set.BijOn L G.edgeSet (Set.Icc 1 G.edgeFinset.card))
    (inj : ∀ u v : V n, u ≠ v → (∑ e ∈ G.incidenceFinset u, L e) ≠
      ∑ e ∈ G.incidenceFinset v, L e) : Antimagic G := by
  rename_i i
  have e : i = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst i
  exact ⟨L,bij,inj⟩

set_option maxHeartbeats 6000000 in
lemma large (x : V n) (con : G.Connected) (maxd : ∀ u, G.degree u ≤ G.degree x)
    (big : 4 ≤ G.degree x) (bd : n ≤ G.degree x + 3) : Antimagic G := by
  classical
  let S := G.neighborFinset x
  let X := univ \ insert x S
  let W := X.filter fun u => ∃ v ∈ S, G.Adj u v
  let A := S ∪ W
  have sm (v) : v ∈ S ↔ G.Adj x v := mem_neighborFinset _ _ _
  have nx : x ∉ S := by simp [sm]
  have xm (u) : u ∈ X ↔ u ≠ x ∧ u ∉ S := by simp [X]
  have wm (u) : u ∈ W ↔ u ∈ X ∧ ∃ v ∈ S, G.Adj u v := mem_filter
  have ws : W ⊆ X := filter_subset _ _
  have am (u) : u ∈ A ↔ u ∈ S ∨ u ∈ W := mem_union
  have sw : Disjoint S W := disjoint_left.mpr fun u h k => ((xm u).mp (ws k)).2 h
  have ax : x ∉ A := by rw [am,wm,xm]; tauto
  have sa : S ⊆ A := subset_union_left
  have wa : W ⊆ A := subset_union_right
  have sc : S.card = G.degree x := card_neighborFinset_eq_degree _ _
  have ac : A.card = G.degree x + W.card := (card_union_of_disjoint sw).trans (by rw [sc])
  have xc : X.card ≤ 2 := by
    rw [show X = _ from rfl,card_sdiff_of_subset (subset_univ (insert x S)),card_insert_of_notMem nx,
      card_univ,Fintype.card_fin,sc]
    omega
  have wc := (card_le_card ws).trans xc
  have escape (u) (hu : u ∈ X) : W.Nonempty := by
    obtain ⟨p⟩ := con.preconnected u x
    obtain ⟨d,_,a,b⟩ := p.exists_boundary_dart X hu (by simp [xm])
    have e := d.adj
    refine ⟨d.toProd.1,(wm _).mpr ⟨a,d.toProd.2,?_,e⟩⟩
    change d.toProd.2 ∉ X at b
    rw [xm] at b
    have ne : d.toProd.2 ≠ x := by
      intro h
      rw [h] at e
      exact ((xm _).mp a).2 ((sm _).mpr e.symm)
    exact of_not_not fun h => b ⟨ne,h⟩
  have left : (X \ W).card ≤ 1 := by
    rw [card_sdiff_of_subset ws]
    by_cases h : X.Nonempty
    · obtain ⟨u,hu⟩ := h
      have := card_pos.mpr (escape u hu)
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega
  obtain ⟨c,cc,cf⟩ : ∃ c, (W.card = 2 → c ∈ W) ∧ ∀ u ∈ X \ W, u = c := by
    by_cases h : (X \ W).Nonempty
    · obtain ⟨c,hc⟩ := h
      have hc' := card_pos.mpr (show (X \ W).Nonempty from ⟨c,hc⟩)
      rw [card_sdiff_of_subset ws] at hc'
      exact ⟨c,by omega,fun u hu => card_le_one.mp left u hu c hc⟩
    by_cases e : W.card = 2
    · obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < W.card)
      exact ⟨c,fun _ => hc,fun v hv => (h ⟨v,hv⟩).elim⟩
    exact ⟨x,fun h => (e h).elim,fun v hv => (h ⟨v,hv⟩).elim⟩
  obtain ⟨y,hy,z,hz,yz,P,pa,uniq⟩ := chooseParents G S W (by omega) wc
    (fun u hu => ((wm u).mp hu).2)
  have ps (a) (ha : a ∈ W) : P a ∈ S := by rcases (pa a ha).2 with e|e <;> simp [e,hy,hz]
  let Q (v) := if v ∈ S then x else P v
  let E (v) := s(v,Q v)
  have qs (v) (hv : v ∈ S) : Q v = x := if_pos hv
  have qw (v) (hv : v ∈ W) : Q v = P v := if_neg ((xm _).mp (ws hv)).2
  have adj (v) (hv : v ∈ A) : G.Adj v (Q v) := by
    rcases (am v).mp hv with h|h
    · rw [qs v h]; exact ((sm v).mp h).symm
    rw [qw v h]; exact (pa v h).1
  have root (v) (hv : v ∈ A) : Q v = x ∨ Q v ∈ S := by
    rcases (am v).mp hv with h|h
    · exact .inl (qs v h)
    exact .inr ((qw v h).symm ▸ ps v h)
  have ei : Set.InjOn E A := by
    intro u hu v hv e
    rcases Sym2.eq_iff.mp e with h|⟨a,b⟩
    · exact h.1
    have us : u ∈ S := by rw [a]; exact (root v hv).resolve_left (by rw [← a]; exact fun h => ax (h ▸ hu))
    rw [qs u us] at b
    exact (ax (b.symm ▸ hv)).elim
  let T := A.image E
  let R := G.edgeFinset \ T
  have ts : T ⊆ G.edgeFinset := image_subset_iff.mpr fun v hv =>
    mem_edgeFinset.mpr (G.mem_edgeSet.mpr (adj v hv))
  have rc : R.card + A.card = G.edgeFinset.card := by
    have := card_le_card ts
    unfold R
    rw [card_sdiff_of_subset ts,show T.card = A.card from card_image_of_injOn ei] at *
    omega
  have rm (e) : e ∈ R ↔ e ∈ G.edgeSet ∧ e ∉ T := by simp [R]
  have rx (e) (he : e ∈ R) : x ∉ e := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      obtain ⟨ge,nt⟩ := (rm _).mp he
      have ab := G.mem_edgeSet.mp ge
      rcases Sym2.mem_iff.mp h with h|h
      · subst a
        have bs := (sm b).mpr ab
        exact nt (mem_image.mpr ⟨b,sa bs,by simp [E,qs b bs]⟩)
      subst b
      have as' := (sm a).mpr ab.symm
      exact nt (mem_image.mpr ⟨a,sa as',by simp [E,qs a as']⟩)
  let K (v) := W.filter fun a => P a = v
  have km (u v) : v ∈ K u ↔ v ∈ W ∧ P v = u := mem_filter
  have ks (u) : K u ⊆ W := filter_subset _ _
  have ke (u) (hu : u ∈ W) : K u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨a,rfl⟩ := (km u v).mp hv
    exact disjoint_left.mp sw (ps v a) hu
  obtain ⟨l,li,lb,lc⟩ := priority R c
  let I (u : V n) := R.filter fun e => u ∈ e
  let p (u) := ∑ e ∈ I u, l e
  let t := R.card
  obtain ⟨r,ri,rb,ro⟩ := allocate A y z (sa hy) (sa hz) yz K (by
    intro u v hv
    obtain ⟨a,rfl⟩ := (km u v).mp hv
    have ns := ((xm _).mp (ws a)).2
    exact ⟨(pa v a).2,wa a,by grind,by grind⟩) p t
  let L (e) := if h : e ∈ T then t + r (Classical.choose (mem_image.mp h)) else l e
  have lt' (v) (hv : v ∈ A) : L (E v) = t + r v := by
    have h : E v ∈ T := mem_image_of_mem E hv
    rw [show L (E v) = _ from dif_pos h]
    exact congrArg (fun w => t + r w) (ei (Classical.choose_spec (mem_image.mp h)).1 hv
      (Classical.choose_spec (mem_image.mp h)).2)
  have lr (e) (h : e ∈ R) : L e = l e := dif_neg ((rm e).mp h).2
  have splitE (e) (h : e ∈ G.edgeFinset) :
      (e ∈ R ∧ 1 ≤ L e ∧ L e ≤ t) ∨ ∃ v ∈ A, E v = e ∧ L e = t+r v := by
    by_cases he : e ∈ T
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      exact .inr ⟨v,hv,rfl,lt' v hv⟩
    have a : e ∈ R := mem_sdiff.mpr ⟨h,he⟩
    exact .inl ⟨a,by rw [lr e a]; exact lb e a⟩
  have bij : Set.BijOn L G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
    have m (e) (h : e ∈ G.edgeFinset) : 1 ≤ L e ∧ L e ≤ G.edgeFinset.card := by
      change t + A.card = _ at rc
      rcases splitE e h with ⟨_,a,b⟩|⟨v,hv,_,eq⟩
      · omega
      have := rb v hv
      omega
    have i : Set.InjOn L G.edgeFinset := by
      intro e he f hf eq
      rcases splitE e he with ⟨a,b,d⟩|⟨v,hv,rfl,ev⟩ <;>
        rcases splitE f hf with ⟨j,k,o⟩|⟨w,hw,rfl,fw⟩
      · rw [lr e a,lr f j] at eq
        exact li a j eq
      · have := rb w hw; omega
      · have := rb v hv; omega
      exact congrArg E (ri hv hw (by omega))
    refine ⟨fun e he => m e (mem_edgeFinset.mpr he),
      fun e he f hf h => i (mem_edgeFinset.mpr he) (mem_edgeFinset.mpr hf) h,?_⟩
    intro v hv
    obtain ⟨e,he,eq⟩ := mem_image.mp (show v ∈ G.edgeFinset.image L by
      rw [interval i m]; exact mem_Icc.mpr hv)
    exact ⟨e,mem_edgeFinset.mp he,eq⟩
  let w (u) := ∑ e ∈ G.incidenceFinset u, L e
  have im (u e) : e ∈ I u ↔ e ∈ R ∧ u ∈ e := mem_filter
  have il (u e) (h : e ∈ I u) : e ∈ R := ((im u e).mp h).1
  have dec (u) (D : Finset (V n)) (hd : ∀ a, a ∈ D ↔ a ∈ A ∧ u ∈ E a) :
      w u = p u + ∑ v ∈ D, (t+r v) ∧ (I u).card + D.card = G.degree u := by
    have ds : D ⊆ A := fun v h => ((hd v).mp h).1
    have di : Disjoint (I u) (D.image E) := by
      apply Finset.disjoint_left.mpr
      intro e he h
      exact ((rm e).mp (il u e he)).2 (image_mono E ds h)
    have de : G.incidenceFinset u = I u ∪ D.image E := by
      ext e
      rw [mem_incidenceFinset]
      change (e ∈ G.edgeSet ∧ u ∈ e) ↔ _
      rw [mem_union,mem_image,im,rm]
      constructor
      · rintro ⟨ge,ue⟩
        by_cases te : e ∈ T
        · obtain ⟨v,hv,rfl⟩ := mem_image.mp te
          exact .inr ⟨v,(hd v).mpr ⟨hv,ue⟩,rfl⟩
        exact .inl ⟨⟨ge,te⟩,ue⟩
      rintro (⟨⟨ge,_⟩,h⟩|⟨v,hv,rfl⟩)
      · exact ⟨ge,h⟩
      exact ⟨G.mem_edgeSet.mpr (adj v (ds hv)),((hd v).mp hv).2⟩
    constructor
    · unfold w p
      rw [de,sum_union di,sum_image (ei.mono ds)]
      exact congrArg₂ (· + ·) (sum_congr rfl fun e he => lr e (il u e he))
        (sum_congr rfl fun v hv => lt' v (ds hv))
    rw [← card_incidenceFinset_eq_degree,de,card_union_of_disjoint di,card_image_of_injOn (ei.mono ds)]
  have wx : w x + (∑ v ∈ W, r v) = G.degree x*t + ∑ v ∈ A, r v := by
    have a := (dec x S (by
      intro v
      rw [show E v = s(v,Q v) from rfl,Sym2.mem_iff]
      constructor
      · exact fun h => ⟨sa h,.inr (qs v h).symm⟩
      rintro ⟨h,e|e⟩
      · exact (ax (e.symm ▸ h)).elim
      exact ((am v).mp h).resolve_right (fun k => nx (e.symm ▸ ((qw v k).symm ▸ ps v k : Q v ∈ S))))).1
    have empty : I x = ∅ := by
      ext e
      simp only [im,notMem_empty,iff_false]
      exact fun h => rx e h.1 h.2
    rw [a,show p x = 0 by simp [p,empty],zero_add,sum_add_distrib,sum_const,smul_eq_mul,sc,
      show A = S ∪ W from rfl,sum_union sw,add_assoc]
  have info (u) (hu : u ∈ A) :
      w u = cost p r t K u + (t+r u) ∧ (I u).card + (1+(K u).card) = G.degree u := by
    have ux : u ≠ x := fun e => ax (e ▸ hu)
    have un : u ∉ K u := by
      intro h
      exact (adj u hu).ne ((km u u |>.mp h).2.symm.trans (qw u (ks u h)).symm)
    obtain ⟨a,b⟩ := dec u (insert u (K u)) (by
      intro v
      rw [mem_insert,km,show E v = s(v,Q v) from rfl,Sym2.mem_iff]
      constructor
      · rintro (rfl|⟨h,e⟩)
        · exact ⟨hu,.inl rfl⟩
        exact ⟨wa h,.inr (e.symm.trans (qw v h).symm)⟩
      rintro ⟨h,e|e⟩
      · exact .inl e.symm
      have j := ((am v).mp h).resolve_left fun k => ux (e.trans (qs v k))
      exact .inr ⟨j,(qw v j).symm.trans e.symm⟩)
    rw [sum_insert un] at a
    rw [card_insert_of_notMem un] at b
    unfold cost
    constructor <;> omega
  have pb (u) : p u ≤ (I u).card*t := sum_le_card_nsmul _ _ t (fun e he => (lb e (il u e he)).2)
  have pd (u) (hu : u ∈ A) : (I u).card + (1+(K u).card) ≤ G.degree x :=
    (info u hu).2.le.trans (maxd u)
  have hp (u) (hu : u ∈ A) : p u + (1+(K u).card)*t ≤ G.degree x*t := by
    have h := Nat.mul_le_mul_right t (pd u hu)
    rw [add_mul] at h
    exact (Nat.add_le_add_right (pb u) _).trans h
  have pr (e) (he : e ∈ I c) : l e ≤ (I c).card :=
    lc e (il c e he) ((im c e).mp he).2
  have small (d : G.degree x = 4) (h : W.card = 2) : ∃ a ∈ W, p a ≤ t+3 := by
    refine ⟨c,cc h,?_⟩
    have c3 := pd c (wa (cc h))
    have tc := card_le_card (show I c ⊆ R from filter_subset _ _)
    change (I c).card ≤ t at tc
    have su := total (li.mono (show I c ⊆ R from filter_subset _ _))
      (fun e he => ⟨(lb e (il c e he)).1,pr e he⟩)
    change p c * 2 = _ at su
    have c3' : (I c).card ≤ 3 := by omega
    interval_cases (I c).card <;> norm_num at su <;> omega
  have outside (a) (ha : a ∈ W) (e) (he : e ∈ I a) :
      ∃ v, e = s(a,v) ∧ v ≠ a ∧ v ≠ x ∧ v ≠ P a ∧ G.Adj a v := by
    obtain ⟨re,ae⟩ := (im a e).mp he
    obtain ⟨v,rfl⟩ : ∃ v, e = s(a,v) := by
      induction e using Sym2.inductionOn with
      | _ j k =>
        rcases Sym2.mem_iff.mp ae with h|h
        · exact ⟨k,by rw [h]⟩
        exact ⟨j,by rw [h,Sym2.eq_swap]⟩
    have av := G.mem_edgeSet.mp ((rm _).mp re).1
    refine ⟨v,rfl,av.ne.symm,fun h => rx _ re (by simp [h]),?_,av⟩
    intro eq
    exact ((rm _).mp re).2 (mem_image.mpr ⟨a,wa ha,by simp [E,qw a ha,eq]⟩)
  have both : ∀ u ∈ A, ∀ a b, a ≠ b → K u = {a,b} →
      p a ≤ 1 ∧ p b ≤ 1 ∧ ((∃ v ∈ A, v ≠ u ∧ p a < p v ∧ p b < p v) ∨ t = 0 ∨
      (t = 1 ∧ p u = 0 ∧ p a = 1 ∧ p b = 1 ∧ ∀ v ∈ A, v ≠ u → v ≠ a → v ≠ b → p v = 0)) := by
    intro u hu a b ab eq
    have kc : (K u).card = 2 := by simp [eq,ab]
    have w2 : W.card = 2 := le_antisymm wc (kc ▸ card_le_card (ks u))
    have xe : X = K u := (eq_of_subset_of_card_le ((ks u).trans ws) (by omega)).symm
    have all (v) (vx : v ≠ x) : v ∈ A := by
      by_cases vs : v ∈ S
      · exact sa vs
      have h := (xm v).mpr ⟨vx,vs⟩
      rw [xe] at h
      exact wa (ks u h)
    have core (i j) (ne : i ≠ j) (ij : K u = {i,j}) : I i ⊆ {s(a,b)} := by
      obtain ⟨iw,ip⟩ := (km u i).mp (by simp [ij])
      obtain ⟨jw,jp⟩ := (km u j).mp (by simp [ij])
      intro e he
      obtain ⟨v,rfl,vi,vx,vp,av⟩ := outside i iw e he
      have nv : v ∉ S := fun vs => vp (uniq i iw j jw ne (ip.trans jp.symm) v vs av)
      have vv := (xm v).mpr ⟨vx,nv⟩
      rw [xe,ij,mem_insert,mem_singleton] at vv
      have ii : i ∈ K u := by simp [ij]
      have jj : j ∈ K u := by simp [ij]
      rw [eq,mem_insert,mem_singleton] at ii jj
      rw [mem_singleton,Sym2.eq_iff]
      grind
    have ia := core a b ab eq
    have ib := core b a ab.symm (eq.trans (pair_comm _ _))
    have ac' : c = a ∨ c = b := by
      have := ws (cc w2)
      rwa [xe,eq,mem_insert,mem_singleton] at this
    have bnd (i) (ii : I i ⊆ {s(a,b)}) : p i ≤ 1 := by
      have subc : I i ⊆ I c := by
        intro e he
        have := mem_singleton.mp (ii he)
        exact (im _ _).mpr ⟨il i e he,by rw [this,Sym2.mem_iff]; exact ac'⟩
      have cl : (I c).card ≤ 1 := by
        rcases ac' with h|h <;> rw [h]
        · simpa using card_le_card ia
        simpa using card_le_card ib
      have le := sum_le_card_nsmul (I i) l 1 (fun e he => (pr e (subc he)).trans cl)
      simpa [p] using le.trans (show (I i).card • (1 : ℕ) ≤ 1 by simpa using card_le_card ii)
    refine ⟨bnd a ia,bnd b ib,?_⟩
    by_cases h : 1 < t
    · obtain ⟨e,he,et⟩ := mem_image.mp (show t ∈ R.image l by
        rw [interval li lb]; exact mem_Icc.mpr ⟨by omega,le_rfl⟩)
      left
      have each (v) (ve : v ∈ e) (vu : v ≠ u) : ∃ v ∈ A, v ≠ u ∧ 1 < p v :=
        ⟨v,all v (fun h => rx e he (h ▸ ve)),vu,lt_of_lt_of_le (et.symm ▸ h : 1 < l e)
          (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) ((im _ _).mpr ⟨he,ve⟩))⟩
      suffices ∃ v ∈ A, v ≠ u ∧ 1 < p v by
        obtain ⟨v,hv,vu,pv⟩ := this
        exact ⟨v,hv,vu,(bnd a ia).trans_lt pv,(bnd b ib).trans_lt pv⟩
      induction e using Sym2.inductionOn with
      | _ j k =>
        by_cases ju : j = u
        · exact each k (Sym2.mem_mk_right _ _) (fun ku =>
            (G.mem_edgeSet.mp ((rm _).mp he).1).ne (ju.trans ku.symm))
        exact each j (Sym2.mem_mk_left _ _) ju
    by_cases zt : t = 0
    · exact .inr (.inl zt)
    have ot : t = 1 := by omega
    obtain ⟨e,re⟩ := card_eq_one.mp (show R.card = 1 from ot)
    by_cases eh : e = s(a,b)
    · subst e
      have pe (v) : p v = if v = a ∨ v = b then 1 else 0 := by
        have le := lb s(a,b) (by simp [re])
        rw [re,card_singleton] at le
        have val : l s(a,b) = 1 := by omega
        simp [p,I,re,filter_singleton,Sym2.mem_iff]
        split <;> simp [val]
      have nu : u ∉ K u := fun h => by simp [ke u (ks u h)] at h
      rw [eq,mem_insert,mem_singleton] at nu
      right
      exact .inr ⟨ot,by simp [pe,nu],by simp [pe],by simp [pe],fun v _ _ h j => by simp [pe,h,j]⟩
    have zero (i) (ii : I i ⊆ {s(a,b)}) : p i = 0 := by
      have h : I i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have k := il i j hj
        rw [re,mem_singleton] at k
        exact eh (k.symm.trans (mem_singleton.mp (ii hj)))
      simp [p,h]
    have he : e ∈ R := by simp [re]
    have each (v) (ve : v ∈ e) (vu : v ≠ u) :
        ∃ v ∈ A, v ≠ u ∧ p a < p v ∧ p b < p v := by
      have pos := (lb _ he).1.trans (single_le_sum (f := l) (fun _ _ => Nat.zero_le _)
        ((im v e).mpr ⟨he,ve⟩))
      exact ⟨v,all v (fun h => rx e he (h ▸ ve)),vu,by rw [zero a ia]; exact pos,
        by rw [zero b ib]; exact pos⟩
    left
    induction e using Sym2.inductionOn with
    | _ j k =>
      by_cases ju : j = u
      · exact each k (Sym2.mem_mk_right _ _) (fun ku =>
          (G.mem_edgeSet.mp ((rm _).mp he).1).ne (ju.trans ku.symm))
      exact each j (Sym2.mem_mk_left _ _) ju
  have high (u) (hu : u ∈ A) : w x ≠ w u := by
    have e := center A W (G.degree x) t p r K big wc ac wa ri rb ro ks ke
      (fun a u v h j => ((km u a).mp h).2.symm.trans ((km v a).mp j).2)
      (fun a h => ⟨P a,sa (ps a h),(km _ _).mpr ⟨h,rfl⟩⟩) hp small both u hu
    rw [← wx,← (info u hu).1] at e
    omega
  have increasing (u) (hu : u ∈ A) (v) (hv : v ∈ A) (e : r u < r v) : w u < w v := by
    rw [(info u hu).1,(info v hv).1]
    have := ro u hu v hv e
    omega
  have normal (u) (hu : u ∈ insert x A) : t < w u := by
    rcases mem_insert.mp hu with rfl|a
    · have h := sum_le_sum_of_subset (f := r) wa
      have dt : t < G.degree u*t + r y := by
        have := Nat.mul_le_mul_right t big
        have := rb y (sa hy)
        omega
      have sy : r y + (∑ v ∈ W, r v) ≤ ∑ v ∈ A, r v := by
        rw [show A = S ∪ W from rfl,sum_union sw]
        exact Nat.add_le_add_right (single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hy) _
      omega
    rw [(info u a).1]
    have := rb u a
    omega
  have odd (u) (hu : u ∉ insert x A) : u = c ∧ w u ≤ t := by
    simp only [mem_insert,am,not_or] at hu
    have ux := (xm u).mpr ⟨hu.1,hu.2.1⟩
    refine ⟨cf u (mem_sdiff.mpr ⟨ux,hu.2.2⟩),?_⟩
    have empty : ∀ a, a ∈ (∅ : Finset (V n)) ↔ a ∈ A ∧ u ∈ E a := by
      intro a
      simp only [notMem_empty, false_iff,show E a = s(a,Q a) from rfl,Sym2.mem_iff]
      rintro ⟨h,rfl|e⟩
      · exact (not_or.mpr hu.2) ((am _).mp h)
      have := root a h
      rw [← e] at this
      exact this.elim hu.1 hu.2.1
    rw [(dec u ∅ empty).1,sum_empty,add_zero]
    have card : (I u).card ≤ 1 := by
      obtain ⟨b,hb⟩ := escape u ux
      have ne : u ≠ b := fun e => hu.2.2 (e.symm ▸ hb)
      have pair : X = {u,b} := (eq_of_subset_of_card_le
        (show ({u,b} : Finset _) ⊆ X by intro v hv; simp at hv; have := ws hb; grind)
        (by simp [ne,xc])).symm
      suffices I u ⊆ {s(u,b)} by simpa using card_le_card this
      intro e he
      obtain ⟨re,ue⟩ := (im u e).mp he
      obtain ⟨v,rfl⟩ : ∃ v, e = s(u,v) := by
        induction e using Sym2.inductionOn with
        | _ j k =>
          rcases Sym2.mem_iff.mp ue with h|h
          · exact ⟨k,by rw [h]⟩
          exact ⟨j,by rw [h,Sym2.eq_swap]⟩
      have uv := G.mem_edgeSet.mp ((rm _).mp re).1
      have vx := (xm v).mpr ⟨fun h => rx _ re (by simp [h]),
        fun h => hu.2.2 ((wm u).mpr ⟨ux,v,h,uv⟩)⟩
      rw [pair,mem_insert,mem_singleton] at vx
      simp [vx.resolve_left uv.ne.symm]
    exact (pb u).trans (by simpa using Nat.mul_le_mul_right t card)
  refine make G L bij ?_
  intro u v ne
  change w u ≠ w v
  by_cases a : u ∈ insert x A
  · by_cases b : v ∈ insert x A
    · rcases mem_insert.mp a with rfl|ha <;> rcases mem_insert.mp b with rfl|hb
      · contradiction
      · exact high v hb
      · exact (high u ha).symm
      rcases lt_or_gt_of_ne (mt (ri ha hb) ne) with h|h
      · exact (increasing u ha v hb h).ne
      exact (increasing v hb u ha h).ne.symm
    exact ((odd v b).2.trans_lt (normal u a)).ne.symm
  by_cases b : v ∈ insert x A
  · exact ((odd u a).2.trans_lt (normal v b)).ne
  exact (ne ((odd u a).1.trans (odd v b).1.symm)).elim

end HR

open Finset SimpleGraph OMA.S_hartsfield_ringel_antimagic_conjecture

namespace Tiny

variable {n : ℕ}
abbrev Edge (n : ℕ) := Sym2 (Fin n)

-- Each candidate order is a permutation. The kernel checks the bounded search.
def shuffle {α : Type} : List α → ℕ → List α
  | [],_ => []
  | a::l,i => (shuffle l (i/(l.length+1))).insertIdx (i%(l.length+1)) a

def wt (x : Fin n) : List (Edge n) → ℕ
  | [] => 0
  | e::l => (if x ∈ e then l.length+1 else 0) + wt x l

def ok (l : List (Edge n)) : Bool :=
  (List.finRange n).all fun x => (List.finRange n).all fun y =>
    decide (x = y) || wt x l != wt y l ||
      l.all fun e => decide (x ∈ e) == decide (y ∈ e)

def seek (l : List (Edge n)) : ℕ → Bool
  | 0 => ok l
  | k+1 => ok (shuffle l ((k+1)*7919)) || seek l k

def test : List (Edge n) → List (Edge n) → Bool
  | [],l => seek l 25
  | a::s,l => test s l && test s (a::l)

def pool (n : ℕ) := (List.finRange n).flatMap fun a =>
  (((List.finRange n).filter fun b => 0 < a.val && a < b).map fun b => s(a,b))

def base {n : ℕ} (x : Fin n) (d : ℕ) :=
  (((List.finRange n).filter fun b => 0 < b.val && b.val ≤ d).map fun b => s(x,b))

lemma sh {α : Type} (l : List α) (i : ℕ) : (shuffle l i).Perm l := by
  induction l generalizing i with
  | nil => simp [shuffle]
  | cons a l ih =>
    rw [shuffle]
    refine (List.perm_insertIdx _ _ ?_).trans (.cons a (ih _))
    rw [(ih _).length_eq]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

lemma sound (s l : List (Edge n)) (p : Edge n → Bool) (h : test s l = true) :
    ∃ r, List.Perm r ((s.filter p).reverse ++ l) ∧ ok r = true := by
  induction s generalizing l with
  | nil =>
    simp only [test] at h
    simp only [List.filter_nil,List.reverse_nil,List.nil_append]
    generalize 25 = k at h
    induction k with
    | zero => exact ⟨l,.refl _,h⟩
    | succ k ih =>
      rw [seek,Bool.or_eq_true] at h
      exact h.elim (fun e => ⟨_,sh _ _,e⟩) ih
  | cons a s ih =>
    rw [test,Bool.and_eq_true] at h
    cases e : p a
    · simpa [e] using ih l h.1
    simpa [e] using ih (a::l) h.2

def lab (l : List (Edge n)) (e : Edge n) := l.length - l.idxOf e

lemma sums (x : Fin n) (l : List (Edge n)) (nd : l.Nodup) :
    (∑ e ∈ l.toFinset, if x ∈ e then lab l e else 0) = wt x l := by
  induction l with
  | nil => simp [wt]
  | cons e l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [wt,← ih nd,List.toFinset_cons,sum_insert (by simpa)]
    congr 1
    · simp [lab]
    apply sum_congr rfl
    intro f hf
    have ef : e ≠ f := fun h => ne (h.symm ▸ List.mem_toFinset.mp hf)
    simp [lab,List.idxOf_cons_ne l ef]

lemma certify (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (con : G.Connected) (hn : n ≠ 2) (l : List (Edge n))
    (nd : l.Nodup) (el : ∀ e, e ∈ G.edgeSet ↔ e ∈ l) (ol : ok l = true) : Antimagic G := by
  have fe : G.edgeFinset = l.toFinset := by ext; simp [el]
  have len : G.edgeFinset.card = l.length := by rw [fe,List.toFinset_card_of_nodup nd]
  have inj : Set.InjOn (lab l) G.edgeFinset := by
    intro e he f hf eq
    have a := (el _).mp (mem_edgeFinset.mp he)
    have b := (el _).mp (mem_edgeFinset.mp hf)
    have := List.idxOf_lt_length_iff.mpr a
    have := List.idxOf_lt_length_iff.mpr b
    unfold lab at eq
    exact (List.idxOf_inj a).mp (by omega)
  have bd (e) (he : e ∈ G.edgeFinset) : 1 ≤ lab l e ∧ lab l e ≤ G.edgeFinset.card := by
    have := List.idxOf_lt_length_iff.mpr ((el _).mp (mem_edgeFinset.mp he))
    unfold lab
    omega
  apply HR.make G (lab l)
  · refine ⟨fun e he => bd e (mem_edgeFinset.mpr he),
      fun e he f hf h => inj (mem_edgeFinset.mpr he) (mem_edgeFinset.mpr hf) h,?_⟩
    intro v hv
    obtain ⟨e,he,eq⟩ := mem_image.mp (show v ∈ G.edgeFinset.image (lab l) by
      rw [HR.interval inj bd]; exact mem_Icc.mpr hv)
    exact ⟨e,mem_edgeFinset.mp he,eq⟩
  have eq (x) : (∑ e ∈ G.incidenceFinset x, lab l e) = wt x l := by
    rw [← sums x l nd,← sum_filter,← fe]
    congr 1
    ext e
    rw [mem_incidenceFinset,mem_filter,mem_edgeFinset]
    rfl
  intro u v uv h
  rw [eq,eq] at h
  have t := List.all_eq_true.mp (List.all_eq_true.mp ol u (List.mem_finRange _)) v (List.mem_finRange _)
  simp [uv,h] at t
  obtain ⟨w,hw⟩ : ∃ w : Fin n, w ∉ ({u,v} : Set (Fin n)) := by
    by_contra! h
    have e : (univ : Finset (Fin n)) = {u,v} := eq_univ_iff_forall.mpr
      (show ∀ x, x ∈ ({u,v} : Finset _) by simpa using h) |>.symm
    have := congrArg Finset.card e
    simp [uv,hn] at this
  obtain ⟨p⟩ := con.preconnected u w
  obtain ⟨d,_,a,b⟩ := p.exists_boundary_dart {u,v} (by simp) hw
  have j := t s(d.toProd.1,d.toProd.2) ((el _).mp (G.mem_edgeSet.mpr d.adj))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Sym2.mem_iff] at a b j
  grind

def targets (n d : ℕ) := (univ : Finset (Fin n)).filter fun a => 0 < a.val ∧ a.val ≤ d

abbrev Ready (n d : ℕ) (x : Fin n) :=
  (targets n d).card = d ∧ x ∉ targets n d ∧
  (pool n ++ base x d).Nodup ∧
  (∀ a b : Fin n, s(a,b) ∈ pool n ↔ a ≠ b ∧ a ≠ x ∧ b ≠ x) ∧
  (∀ a b : Fin n, s(a,b) ∈ base x d ↔
    (a = x ∧ b ∈ targets n d) ∨ (b = x ∧ a ∈ targets n d)) ∧
  test (pool n) (base x d) = true

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
lemma finiteTest (d : ℕ) (pos : 0 < n) (hn : n ≠ 2) (hd : d < n)
    (lo : n ≤ d+3) (hi : d ≤ 3) : Ready n d ⟨0,pos⟩ := by
  have : n ≤ 6 := by omega
  interval_cases n <;> interval_cases d <;> first | omega | decide +kernel +revert

lemma matchSets (A B : Finset (Fin n)) (a b : Fin n) (ha : a ∉ A) (hb : b ∉ B)
    (c : A.card = B.card) : ∃ f : Equiv.Perm (Fin n), f a = b ∧ ∀ u, f u ∈ B ↔ u ∈ A := by
  classical
  have card : Fintype.card (A : Set (Fin n)) = Fintype.card (B : Set (Fin n)) := by simpa using c
  let e := Fintype.equivOfCardEq card
  obtain ⟨g,hg⟩ := (Equiv.Set.compl e).symm (Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,card]))
  have gm (u) : g u ∈ B ↔ u ∈ A := by
    constructor
    · intro h
      obtain ⟨v,hv⟩ := e.surjective ⟨g u,h⟩
      have j := hg v
      rw [hv] at j
      exact g.injective j ▸ v.property
    intro h
    exact (hg ⟨u,h⟩).symm ▸ (e ⟨u,h⟩).property
  refine ⟨g.trans (Equiv.swap (g a) b),by simp,?_⟩
  intro u
  rw [← gm,Equiv.trans_apply]
  by_cases e1 : g u = g a
  · simp [e1,hb,gm,ha]
  by_cases e2 : g u = b
  · simp [e2,hb,gm,ha]
  rw [Equiv.swap_apply_of_ne_of_ne e1 e2]

lemma small (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n)
    (con : G.Connected) (hn : n ≠ 2) (bd : n ≤ G.degree x + 3) (sm : G.degree x ≤ 3) :
    Antimagic G := by
  classical
  let d := G.degree x
  have pos : 0 < n := Nat.zero_lt_of_lt x.isLt
  let a : Fin n := ⟨0,pos⟩
  have ready : Ready n d a := finiteTest d pos hn (by
    simpa [d] using G.degree_lt_card_verts x) bd sm
  obtain ⟨tc,na,nd,pp,bb,t⟩ := ready
  obtain ⟨f,fx,fm⟩ := matchSets (targets n d) (G.neighborFinset x) a x na
    (by simp) (by rw [tc,card_neighborFinset_eq_degree])
  let H := G.comap f
  have adj (v) : H.Adj a v ↔ v ∈ targets n d := by
    change G.Adj (f a) (f v) ↔ _
    rw [fx,← mem_neighborFinset]
    exact fm v
  let p (e : Edge n) := decide (e ∈ H.edgeSet)
  obtain ⟨l,perm,o⟩ := sound _ _ p t
  apply OMA.R_hartsfield_ringel_antimagic_conjecture_R3.antimagic_of_iso (Iso.comap f G)
  refine certify H ((Iso.connected_iff (Iso.comap f G)).mpr con) hn l ?_ ?_ o
  · rw [perm.nodup_iff,List.nodup_append]
    obtain ⟨hn₁,hn₂,dis⟩ := List.nodup_append.mp nd
    refine ⟨List.nodup_reverse.mpr (hn₁.filter p),hn₂,?_⟩
    exact fun u hu => dis u (List.mem_filter.mp (List.mem_reverse.mp hu)).1
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [perm.mem_iff,List.mem_append,List.mem_reverse,List.mem_filter,pp,bb]
    simp only [p,decide_eq_true_eq,mem_edgeSet]
    have := @SimpleGraph.Adj.ne _ H u v
    have := H.adj_comm (u := u) (v := v)
    grind

end Tiny

theorem OMA.solution : OMA.R_hartsfield_ringel_antimagic_conjecture_R3.H1 := by
  intro n G inst con no hi
  obtain ⟨v,hv⟩ := hi
  obtain ⟨x,_,mx⟩ := exists_max_image univ (fun j => G.degree j) ⟨v,mem_univ _⟩
  have m (u) := mx u (mem_univ _)
  have bd := hv.trans (Nat.add_le_add_right (m v) 3)
  by_cases big : 4 ≤ G.degree x
  · exact HR.large G x con m big bd
  apply Tiny.small G x con _ bd (by omega)
  rintro rfl
  apply no
  refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
  intro a b
  change (⊤ : SimpleGraph (Fin 2)).Adj a b ↔ G.Adj a b
  rw [top_adj]
  refine ⟨fun ne => ?_,fun h => h.ne⟩
  obtain ⟨c,hc⟩ := con.preconnected.exists_adj_of_nontrivial a
  have := hc.ne
  have cb : c = b := by omega
  exact cb ▸ hc
