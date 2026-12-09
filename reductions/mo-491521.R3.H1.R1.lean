import OMAReductions.R_mo_491521_R3
import Mathlib

open scoped BigOperators
open Finset

namespace HammingSignedScore

/-- Summation by parts, retaining the weights as an arbitrary integer sequence. -/
theorem prefix_score (a w : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, a i * w i) =
      a n * (∑ j ∈ range n, w j) +
        ∑ i ∈ range n, (a i - a (i+1)) * (∑ j ∈ range (i+1), w j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (a i - a (i+1)) * _)]
    rw [sum_range_succ w]
    ring

/-- The prefix count goes up precisely at a marked edge. -/
private theorem prefix_card (S : Finset ℕ) (i : ℕ) :
    (S.filter (· < i+1)).card = (S.filter (· < i)).card + if i ∈ S then 1 else 0 := by
  classical
  by_cases hi : i ∈ S
  · have he : S.filter (· < i+1) = insert i (S.filter (· < i)) := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hj, hj'⟩
        by_cases h : j=i
        · exact Or.inl h
        · exact Or.inr ⟨hj, by omega⟩
      · rintro (rfl | ⟨hj,hj'⟩)
        · exact ⟨hi, by omega⟩
        · exact ⟨hj, by omega⟩
    rw [he]
    simp [hi]
  · have he : S.filter (· < i+1) = S.filter (· < i) := by
      ext j
      simp only [mem_filter]
      constructor
      · rintro ⟨hj,hj'⟩
        refine ⟨hj, ?_⟩
        have h : j ≠ i := fun h => hi (h ▸ hj)
        omega
      · rintro ⟨hj,hj'⟩
        exact ⟨hj,by omega⟩
    rw [he]
    simp [hi]

/-- The marked-edge score is the sum of signs at the individual coordinates. -/
theorem marked_score (S : Finset ℕ) (w : ℕ → ℤ) (n : ℕ)
    (hS : ∀ i ∈ S, i < n) :
    (∑ i ∈ range n, (-1 : ℤ)^(S.filter (· < i)).card * w i) =
      (-1 : ℤ)^S.card * (∑ j ∈ range n, w j) +
        ∑ i ∈ range n,
          (if i ∈ S then 2*(-1 : ℤ)^(S.filter (· < i)).card else 0) *
            (∑ j ∈ range (i+1), w j) := by
  classical
  rw [prefix_score (fun i => (-1 : ℤ)^(S.filter (· < i)).card)]
  simp only [filter_eq_self.mpr hS]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [prefix_card]
  by_cases hi : i ∈ S
  · simp only [hi, if_true, pow_succ]
    ring
  · simp [hi]

/-- A matching coordinate contributes one and a mismatch contributes minus one. -/
theorem sign_eq_hamming {ι : Type*} [Fintype ι] (x y : ι → Bool) :
    (∑ i : ι, if x i = y i then (1 : ℤ) else -1) =
      (Fintype.card ι : ℤ) - 2 * (hammingDist x y : ℤ) := by
  classical
  have hsign (i : ι) : (if x i = y i then (1 : ℤ) else -1) =
      1 - 2 * (if x i ≠ y i then (1 : ℤ) else 0) := by
    by_cases h : x i = y i <;> simp [h]
  simp_rw [hsign]
  rw [sum_sub_distrib, ← mul_sum]
  have hc : (∑ i : ι, if x i ≠ y i then (1 : ℤ) else 0) =
      ((univ.filter fun i => x i ≠ y i).card : ℤ) := by
    rw [← sum_filter]
    simp
  rw [hc]
  simp [hammingDist]


/-- Start with the alternating word and flip its phase at each marked edge. -/
private def markedBit (S : Finset ℕ) (alt : ℕ → Bool) (i : ℕ) : Bool :=
  if Even (S.filter (· < i)).card then alt i else !(alt i)

/-- For an alternating baseline, consecutive encoded bits agree exactly
at the marked edges. -/
theorem marked_eq_next_iff (S : Finset ℕ) (alt : ℕ → Bool) (i : ℕ)
    (halt : alt (i+1) = !(alt i)) :
    markedBit S alt i = markedBit S alt (i+1) ↔ i ∈ S := by
  unfold markedBit
  rw [prefix_card, halt]
  by_cases hi : i ∈ S <;> by_cases he : Even (S.filter (· < i)).card <;>
    cases ha : alt i <;> simp [hi, he, Nat.even_add_one]


/-- The starting bit and equality pattern on the edges recover all the bits
up to the final coordinate. -/
theorem determined_by_edges (n : ℕ) (x y : ℕ → Bool) (hstart : x 0 = y 0)
    (hedge : ∀ i < n, x i = x (i+1) ↔ y i = y (i+1)) :
    ∀ i ≤ n, x i = y i := by
  intro i
  induction i with
  | zero => exact fun _ => hstart
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have h := hedge i (by omega)
    rw [← hprev] at h
    change x (i+1) = y (i+1)
    cases hx : x i <;> cases hu : x (i+1) <;> cases hv : y (i+1) <;>
      simp_all

/-- The score appearing in the residual split is the number of agreements
minus the number of disagreements with the word encoded by the marks. -/
theorem score_eq_distance (S : Finset ℕ) (n : ℕ) (hS : ∀ i ∈ S, i < n)
    (alt y : ℕ → Bool) :
    let w (i : ℕ) : ℤ := if alt i = y i then 1 else -1
    (-1 : ℤ)^S.card * (∑ j ∈ range n, w j) +
        (∑ i ∈ range n,
          (if i ∈ S then 2*(-1 : ℤ)^(S.filter (· < i)).card else 0) *
            (∑ j ∈ range (i+1), w j)) =
      (n : ℤ) - 2 * (hammingDist (fun i : Fin n => markedBit S alt i.val)
        (fun i : Fin n => y i.val) : ℤ) := by
  dsimp
  rw [← marked_score S _ n hS]
  have hsign (i : ℕ) :
      (-1 : ℤ)^(S.filter (· < i)).card * (if alt i = y i then 1 else -1) =
        (if markedBit S alt i = y i then 1 else -1) := by
    rcases Nat.even_or_odd (S.filter (· < i)).card with h | h
    · simp [markedBit, h, h.neg_one_pow]
    · rw [h.neg_one_pow]
      cases ha : alt i <;> cases hy : y i <;> simp [markedBit,h,ha]
  simp_rw [hsign]
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    if markedBit S alt i = y i then (1 : ℤ) else -1)]
  rw [sign_eq_hamming, Fintype.card_fin]

/-- For the residual split, the two outer score cutoffs are exactly the
inside-ball conditions for one word or its complement. -/
theorem symmetric_cutoff {n r s d : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ (n : ℤ)-2*d)
      ↔ d ≤ r ∨ n-d ≤ r := by
  omega

/-- The asymmetric score cutoff includes one side of the next sphere. -/
theorem boundary_cutoff {n r s d : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ (n : ℤ)-2*d)
      ↔ d ≤ r+1 ∨ n-d ≤ r := by
  omega

/-- The signed predicate becomes two inside-ball cases and one boundary
case, written in terms of the number of jumps. -/
theorem residual_predicate {n r s d j k : ℕ} (hn : n = 2*r+s+2) (hd : d ≤ n) :
    ((k < j ∧ ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ)+2 ≤ (n : ℤ)-2*d)) ∨
      (j = k ∧ ((n : ℤ)-2*d ≤ -(s : ℤ)-2 ∨ (s : ℤ) ≤ (n : ℤ)-2*d))) ↔
    (k ≤ j ∧ (d ≤ r ∨ n-d ≤ r)) ∨ (j = k ∧ d = r+1) := by
  rw [symmetric_cutoff hn hd, boundary_cutoff hn hd]
  omega

end HammingSignedScore

open Finset HammingSignedScore

namespace HammingEdgeBijection

/-- The alternating reference word begins with one. -/
private def alt : ℕ → Bool
  | 0 => true
  | n+1 => !(alt n)

/-- Encode a set of equal edges as a word whose first bit is one. -/
private def encode {n : ℕ} (S : Finset (Fin n)) (i : Fin (n+1)) : Bool :=
  markedBit (S.map Fin.valEmbedding) alt i.val

/-- Recover the equal edges of a word. -/
private def decode {n : ℕ} (x : Fin (n+1) → Bool) : Finset (Fin n) :=
  univ.filter (fun i => x i.castSucc = x i.succ)

theorem encode_start {n : ℕ} (S : Finset (Fin n)) : encode S 0 = true := by
  simp [encode, markedBit, alt]

theorem encode_edges {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    encode S i.castSucc = encode S i.succ ↔ i ∈ S := by
  change markedBit (S.map Fin.valEmbedding) alt i.val =
    markedBit (S.map Fin.valEmbedding) alt (i.val+1) ↔ i ∈ S
  rw [marked_eq_next_iff _ _ _ (by rfl)]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_map.mp h
    exact (Fin.ext he) ▸ hj
  · intro h
    exact mem_map.mpr ⟨i,h,rfl⟩

theorem decode_encode {n : ℕ} (S : Finset (Fin n)) : decode (encode S) = S := by
  ext i
  simp [decode, encode_edges]

theorem encode_decode {n : ℕ} (x : Fin (n+1) → Bool) (hx : x 0 = true) :
    encode (decode x) = x := by
  let pad (y : Fin (n+1) → Bool) (i : ℕ) : Bool :=
    if h : i < n+1 then y ⟨i,h⟩ else false
  let y := encode (decode x)
  have h0 : pad y 0 = pad x 0 := by
    have hpos : 0 < n+1 := Nat.zero_lt_succ n
    simp only [pad, hpos, dite_true]
    change y 0 = x 0
    rw [hx]
    exact encode_start _
  have he (i : ℕ) (hi : i < n) :
      pad y i = pad y (i+1) ↔ pad x i = pad x (i+1) := by
    have h1 : i < n+1 := by omega
    have h2 : i+1 < n+1 := by omega
    simp only [pad, h1, h2, dite_true]
    change y (Fin.castSucc ⟨i,hi⟩) = y (Fin.succ ⟨i,hi⟩) ↔
      x (Fin.castSucc ⟨i,hi⟩) = x (Fin.succ ⟨i,hi⟩)
    rw [encode_edges]
    simp [decode]
  funext i
  have hi : i.val ≤ n := by have := i.isLt; omega
  have hh := determined_by_edges n (pad y) (pad x) h0 he i.val hi
  simpa only [pad, i.isLt, dite_true] using hh

/-- Equal edge sets are in bijection with words whose first bit is one. -/
private def edgeEquiv (n : ℕ) : Finset (Fin n) ≃ {x : Fin (n+1) → Bool // x 0 = true} where
  toFun S := ⟨encode S, encode_start S⟩
  invFun x := decode x.val
  left_inv := decode_encode
  right_inv x := Subtype.ext (encode_decode x.val x.property)

private def jumps {n : ℕ} (x : Fin (n+1) → Bool) : ℕ :=
  (univ.filter (fun i : Fin n => x i.castSucc ≠ x i.succ)).card


end HammingEdgeBijection

open Finset

namespace HammingFinBridge
open HammingEdgeBijection

private def asBool {n : ℕ} (x : Fin n → Fin 2) : Fin n → Bool :=
  fun i => finTwoEquiv (x i)

theorem dist_asBool {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist (asBool x) (asBool y) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext i
  simp [asBool]

theorem jumps_asBool {n : ℕ} (x : Fin (n+1) → Fin 2) :
    HammingEdgeBijection.jumps (asBool x) = OMA.S_mo_491521.jumps x := by
  unfold HammingEdgeBijection.jumps OMA.S_mo_491521.jumps
  refine card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, i.succ, rfl, ?_⟩
    exact fun h => (mem_filter.mp hi).2 (congrArg finTwoEquiv h)
  · exact fun _ _ _ _ h => Fin.castSucc_injective n h
  · intro i hi
    obtain ⟨j, hj, hd⟩ := (mem_filter.mp hi).2
    have hlt : i.val < n := by have := j.isLt; omega
    let a : Fin n := ⟨i.val,hlt⟩
    have ha : a.castSucc = i := Fin.ext rfl
    have hb : a.succ = j := Fin.ext hj.symm
    refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,ha⟩
    simpa [asBool,ha,hb] using hd

/-- Transport a filtered cardinality from finite-two words to Boolean words. -/
theorem count_asBool {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    ((univ : Finset (Fin n → Fin 2)).filter (fun x => P (asBool x))).card =
      ((univ : Finset (Fin n → Bool)).filter P).card := by
  classical
  refine card_bij (fun x _ => asBool x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    funext i
    exact finTwoEquiv.injective (congrFun h i)
  · intro x hx
    let y : Fin n → Fin 2 := fun i => finTwoEquiv.symm (x i)
    have h : asBool y = x := by ext i; simp [asBool,y]
    refine ⟨y, mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩
    rw [h]
    exact (mem_filter.mp hx).2

end HammingFinBridge

namespace HammingK2Walk
open Finset

/-- An integer path whose steps are at most one crosses every intermediate height. -/
theorem hits {A : ℕ → ℤ} {n a b : ℕ}
    (step : ∀ i < n, A (i+1) - A i ≤ 1 ∧ A i - A (i+1) ≤ 1)
    (ab : a ≤ b) (bn : b ≤ n) {h : ℤ}
    (hh : (A a ≤ h ∧ h ≤ A b) ∨ (A b ≤ h ∧ h ≤ A a)) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ A t = h := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact ⟨0, by omega, by omega, by omega⟩
  | succ b ih =>
    by_cases he : A (b+1) = h
    · exact ⟨b+1, ab, by omega, he⟩
    have hs := step b (by omega)
    have hab : a ≤ b := by
      by_contra! hb
      have eq : a = b+1 := le_antisymm ab (Nat.succ_le_of_lt hb)
      rw [eq] at hh
      rcases hh with hh | hh
      · exact he (le_antisymm hh.1 hh.2)
      · exact he (le_antisymm hh.1 hh.2)
    have hb : (A a ≤ h ∧ h ≤ A b) ∨ (A b ≤ h ∧ h ≤ A a) := by omega
    obtain ⟨t,hat,htb,heq⟩ := ih hab (by omega) hb
    exact ⟨t,hat,htb.trans (Nat.le_succ b),heq⟩

private abbrev lowTimes (A : ℕ → ℤ) (n : ℕ) (u : ℤ) :=
  (Ioo 0 n).filter fun t => A t ≤ u

private abbrev highTimes (A : ℕ → ℤ) (n : ℕ) (v : ℤ) :=
  (Ioo 0 n).filter fun t => v ≤ A t

private abbrev pairs (A : ℕ → ℤ) (n : ℕ) (d : ℤ) :=
  ((Ioo 0 n) ×ˢ (Ioo 0 n)).filter fun p => p.1 < p.2 ∧ A p.2 - A p.1 = d

private theorem card_le_pairs_left {A : ℕ → ℤ} {n : ℕ} {d : ℤ} {S : Finset ℕ}
    (h : ∀ a ∈ S, ∃ b, (a,b) ∈ pairs A n d) :
    S.card ≤ (pairs A n d).card := by
  classical
  let f (a : S) : pairs A n d :=
    ⟨(a.val, (h a.val a.property).choose), (h a.val a.property).choose_spec⟩
  apply card_le_card_of_injective (f := f)
  intro a b hab
  exact Subtype.ext (congrArg (fun p : pairs A n d => p.val.1) hab)

private theorem card_le_pairs_right {A : ℕ → ℤ} {n : ℕ} {d : ℤ} {S : Finset ℕ}
    (h : ∀ b ∈ S, ∃ a, (a,b) ∈ pairs A n d) :
    S.card ≤ (pairs A n d).card := by
  classical
  let f (b : S) : pairs A n d :=
    ⟨((h b.val b.property).choose,b.val), (h b.val b.property).choose_spec⟩
  apply card_le_card_of_injective (f := f)
  intro a b hab
  exact Subtype.ext (congrArg (fun p : pairs A n d => p.val.2) hab)

/-- When one constant is in the ball, each tail admits an injection into the same
set of increasing pairs.  The size bounds need not use disjoint images. -/
theorem rising_tail_bounds {A : ℕ → ℤ} {n : ℕ} {u v d : ℤ}
    (step : ∀ i < n, A (i+1) - A i ≤ 1 ∧ A i - A (i+1) ≤ 1)
    (h0 : A 0 = 0) (hn : A n = u+v) (hd : 1 ≤ d) (dv : d < v) :
    (lowTimes A n u).card ≤ (pairs A n d).card ∧
      (highTimes A n v).card ≤ (pairs A n d).card := by
  constructor
  · apply card_le_pairs_left
    intro a ha
    simp only [lowTimes, mem_filter, mem_Ioo] at ha
    obtain ⟨b, hab, hbn, he⟩ :=
      hits step ha.1.2.le (le_refl n) (h := A a+d) (Or.inl ⟨by omega, by omega⟩)
    have hn' : b < n := by
      by_contra! h
      obtain rfl : b = n := by omega
      omega
    have hab' : a < b := by
      by_contra! h
      obtain rfl : b = a := by omega
      omega
    exact ⟨b, by simp only [pairs, mem_filter, mem_product, mem_Ioo]; omega⟩
  · apply card_le_pairs_right
    intro b hb
    simp only [highTimes, mem_filter, mem_Ioo] at hb
    obtain ⟨a, h0a, hab, he⟩ :=
      hits step (Nat.zero_le b) hb.1.2.le (h := A b-d) (Or.inl ⟨by omega, by omega⟩)
    have h0' : 0 < a := by
      by_contra! h
      obtain rfl : a = 0 := by omega
      omega
    have hab' : a < b := by
      by_contra! h
      obtain rfl : a = b := by omega
      omega
    exact ⟨a, by simp only [pairs, mem_filter, mem_product, mem_Ioo]; omega⟩

/-- When both constants are outside the ball and the required drop is positive,
each tail injects into the set of decreasing pairs. -/
theorem falling_tail_bounds {A : ℕ → ℤ} {n : ℕ} {u v d : ℤ}
    (step : ∀ i < n, A (i+1) - A i ≤ 1 ∧ A i - A (i+1) ≤ 1)
    (hd : 1 ≤ d) (hstart : u+d < A 0) (hend : A n < v-d) :
    (lowTimes A n u).card ≤ (pairs A n (-d)).card ∧
      (highTimes A n v).card ≤ (pairs A n (-d)).card := by
  constructor
  · apply card_le_pairs_right
    intro b hb
    simp only [lowTimes, mem_filter, mem_Ioo] at hb
    obtain ⟨a, h0a, hab, he⟩ :=
      hits step (Nat.zero_le b) hb.1.2.le (h := A b+d) (Or.inr ⟨by omega, by omega⟩)
    have h0' : 0 < a := by
      by_contra! h
      obtain rfl : a = 0 := by omega
      omega
    have hab' : a < b := by
      by_contra! h
      obtain rfl : a = b := by omega
      omega
    exact ⟨a, by simp only [pairs, mem_filter, mem_product, mem_Ioo]; omega⟩
  · apply card_le_pairs_left
    intro a ha
    simp only [highTimes, mem_filter, mem_Ioo] at ha
    obtain ⟨b, hab, hbn, he⟩ :=
      hits step ha.1.2.le (le_refl n) (h := A a-d) (Or.inr ⟨by omega, by omega⟩)
    have hn' : b < n := by
      by_contra! h
      obtain rfl : b = n := by omega
      omega
    have hab' : a < b := by
      by_contra! h
      obtain rfl : b = a := by omega
      omega
    exact ⟨b, by simp only [pairs, mem_filter, mem_product, mem_Ioo]; omega⟩

/-- If both sides are visited, all strict intermediate heights consume distinct internal times. -/
theorem tails_card {A : ℕ → ℤ} {n r : ℕ} {u v : ℤ}
    (step : ∀ i < n, A (i+1) - A i ≤ 1 ∧ A i - A (i+1) ≤ 1)
    (hn : 2*r+4 ≤ n) (gap : v-u = (n : ℤ)-2*r)
    (low : ∃ a ≤ n, A a ≤ u) (high : ∃ b ≤ n, v ≤ A b) :
    (lowTimes A n u).card + (highTimes A n v).card ≤ 2*r := by
  classical
  let middle := (Ioo 0 n).filter fun t => u < A t ∧ A t < v
  have middle_hits (h : Ioo u v) : ∃ t ∈ middle, A t = h.val := by
    obtain ⟨a,han,ha⟩ := low
    obtain ⟨b,hbn,hb⟩ := high
    have hv : u < h.val ∧ h.val < v := mem_Ioo.mp h.property
    have hv' : A a < h.val ∧ h.val < A b := ⟨lt_of_le_of_lt ha hv.1,lt_of_lt_of_le hv.2 hb⟩
    have put (x y t : ℕ) (xt : x ≤ t) (ty : t ≤ y) (yn : y ≤ n)
        (hne : A x ≠ h.val) (hne' : A y ≠ h.val) (he : A t = h.val) :
        ∃ t ∈ middle, A t = h.val := by
      have hxt : x < t := lt_of_le_of_ne xt (fun eq => hne (eq ▸ he))
      have hty : t < y := lt_of_le_of_ne ty (fun eq => hne' (eq ▸ he))
      exact ⟨t, by simp only [middle,mem_filter,mem_Ioo]; exact ⟨⟨by omega,by omega⟩,he ▸ hv⟩,he⟩
    rcases le_total a b with hab | hba
    · obtain ⟨t,hat,htb,he⟩ := hits step hab hbn (Or.inl ⟨hv'.1.le,hv'.2.le⟩)
      exact put a b t hat htb hbn hv'.1.ne hv'.2.ne' he
    · obtain ⟨t,hbt,hta,he⟩ := hits step hba han (Or.inr ⟨hv'.1.le,hv'.2.le⟩)
      exact put b a t hbt hta han hv'.2.ne' hv'.1.ne he
  let f (h : Ioo u v) : middle := ⟨(middle_hits h).choose,(middle_hits h).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro h j he
    apply Subtype.ext
    exact (middle_hits h).choose_spec.2.symm.trans
      ((congrArg (fun t : middle => A t.val) he).trans (middle_hits j).choose_spec.2)
  have hmid := card_le_card_of_injective hf
  rw [Int.card_Ioo] at hmid
  have huv : u < v := by omega
  have hdis : Disjoint (lowTimes A n u) (highTimes A n v) := by
    rw [disjoint_left]
    intro t ht ht'
    simp only [lowTimes, highTimes, mem_filter] at ht ht'
    omega
  have hdis' : Disjoint (lowTimes A n u ∪ highTimes A n v) middle := by
    rw [disjoint_left]
    intro t ht ht'
    simp only [lowTimes, highTimes, middle, mem_union, mem_filter] at ht ht'
    omega
  have hsub : (lowTimes A n u ∪ highTimes A n v) ∪ middle ⊆ Ioo 0 n := by
    intro t ht
    simp only [lowTimes, highTimes, middle, mem_union, mem_filter] at ht
    rcases ht with (ht | ht) | ht <;> exact ht.1
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis', card_union_of_disjoint hdis, Nat.card_Ioo] at hc
  omega

/-- Repeated visits to any chosen heights are charged to equal-height pairs. -/
theorem repeated_height_card {A : ℕ → ℤ} {n : ℕ} (S : Finset ℕ) (hS : S ⊆ Ioo 0 n) :
    S.card ≤ (S.image A).card + (pairs A n 0).card := by
  classical
  let first (h : ℤ) : ℕ :=
    if he : (S.filter (fun t => A t = h)).Nonempty then (S.filter (fun t => A t = h)).min' he else 0
  have minAt (t : ℕ) (ht : t ∈ S) : first (A t) ∈ S ∧ A (first (A t)) = A t ∧ first (A t) ≤ t := by
    have hm : t ∈ S.filter (fun z => A z = A t) := mem_filter.mpr ⟨ht,rfl⟩
    have he : (S.filter (fun z => A z = A t)).Nonempty := ⟨t,hm⟩
    have hp := mem_filter.mp (min'_mem _ he)
    exact ⟨by simpa only [first,dif_pos he] using hp.1,
      by simpa only [first,dif_pos he] using hp.2,
      by simpa only [first,dif_pos he] using min'_le _ _ hm⟩
  let reps := S.filter (fun t => first (A t) = t)
  let rest := S.filter (fun t => first (A t) ≠ t)
  have hrep : reps.card ≤ (S.image A).card := by
    apply card_le_card_of_injOn A
    · intro t ht
      exact mem_image.mpr ⟨t,(mem_filter.mp ht).1,rfl⟩
    · intro t ht w hw eq
      exact (mem_filter.mp ht).2.symm.trans ((congrArg first eq).trans (mem_filter.mp hw).2)
  have hrest : rest.card ≤ (pairs A n 0).card := by
    apply card_le_pairs_right
    intro t ht
    have hh := mem_filter.mp ht
    have hm := minAt t hh.1
    refine ⟨first (A t), mem_filter.mpr ⟨mem_product.mpr ⟨hS hm.1,hS hh.1⟩, ?_, ?_⟩⟩
    · exact lt_of_le_of_ne hm.2.2 hh.2
    · rw [hm.2.1,sub_self]
  have hs : reps.card + rest.card = S.card := card_filter_add_card_filter_not (s := S) _
  omega

/-- Total downward movement bounds the sum of the two excursions beyond the endpoints.
The abstract budget tracks the number of downward steps so far. -/
theorem excursion_budget {A down : ℕ → ℤ} {n i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (h₀ : down 0 = 0) (hT : A 0 ≤ A n)
    (mono : Monotone down)
    (drop : ∀ a b : ℕ, a ≤ b → A a - A b ≤ down b - down a) :
    A 0 - A i + (A j - A n) ≤ down n := by
  rcases le_total i j with hij | hji
  · have h1 := drop 0 i (Nat.zero_le i)
    have h2 := drop j n hj
    have h3 := mono hij
    omega
  · have h1 := drop j i hji
    have h2 := mono hi
    have h3 := mono (Nat.zero_le j)
    omega

theorem rising_residual {A : ℕ → ℤ} {n r : ℕ} {u v d : ℤ}
    (step : ∀ i < n, A (i+1) - A i ≤ 1 ∧ A i - A (i+1) ≤ 1)
    (hn : 2*r+4 ≤ n) (gap : v-u = (n : ℤ)-2*r)
    (h₀ : A 0 = 0) (ht : A n = u+v) (hu : 0 ≤ u) (hd : 1 ≤ d) (hv : d < v) :
    (lowTimes A n u).card + (highTimes A n v).card + 1 ≤ r+1+(pairs A n d).card := by
  have ⟨hl,hh⟩ := rising_tail_bounds step h₀ ht hd hv
  have hb := tails_card step hn gap ⟨0,Nat.zero_le n,by omega⟩ ⟨n,le_rfl,by omega⟩
  omega

theorem falling_residual {A : ℕ → ℤ} {n r : ℕ} {u v d : ℤ}
    (step : ∀ i < n, A (i+1) - A i ≤ 1 ∧ A i - A (i+1) ≤ 1)
    (hn : 2*r+4 ≤ n) (gap : v-u = (n : ℤ)-2*r)
    (hd : 1 ≤ d) (h₀ : u+d < A 0) (ht : A n < v-d) :
    (lowTimes A n u).card + (highTimes A n v).card ≤ r+(pairs A n (-d)).card := by
  have ⟨hl,hh⟩ := falling_tail_bounds step hd h₀ ht
  by_cases hL : (lowTimes A n u).Nonempty
  · by_cases hH : (highTimes A n v).Nonempty
    · obtain ⟨a,ha⟩ := hL
      obtain ⟨b,hb⟩ := hH
      simp only [lowTimes, highTimes, mem_filter, mem_Ioo] at ha hb
      have hc := tails_card step hn gap ⟨a,ha.1.2.le,ha.2⟩ ⟨b,hb.1.2.le,hb.2⟩
      omega
    · rw [not_nonempty_iff_eq_empty.mp hH,card_empty,add_zero]
      omega
  · rw [not_nonempty_iff_eq_empty.mp hL,card_empty,zero_add]
    omega

theorem equal_residual {A down : ℕ → ℤ} {n r : ℕ}
    (hT : A 0 ≤ A n) (h₀ : down 0 = 0) (hD : down n = (r : ℤ)+1)
    (mono : Monotone down)
    (drop : ∀ a b : ℕ, a ≤ b → A a - A b ≤ down b - down a) :
    (lowTimes A n (A 0-1)).card + (highTimes A n (A n+1)).card ≤
      r+1+(pairs A n 0).card := by
  classical
  let S := lowTimes A n (A 0-1) ∪ highTimes A n (A n+1)
  have hsub : S ⊆ Ioo 0 n := by
    intro t ht
    simp only [S, lowTimes, highTimes, mem_union, mem_filter] at ht
    exact ht.elim And.left And.left
  have hdis : Disjoint (lowTimes A n (A 0-1)) (highTimes A n (A n+1)) := by
    rw [disjoint_left]
    intro t ht hu
    simp only [lowTimes, highTimes, mem_filter] at ht hu
    omega
  have hc := repeated_height_card (A := A) S hsub
  rw [show S.card = _ from card_union_of_disjoint hdis] at hc
  have hn' : (Icc 0 n : Finset ℕ).Nonempty := ⟨0,mem_Icc.mpr ⟨le_rfl,Nat.zero_le n⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image (Icc 0 n) A hn'
  obtain ⟨j,hj,hmax⟩ := exists_max_image (Icc 0 n) A hn'
  have lo : A i ≤ A 0 := hmin 0 (mem_Icc.mpr ⟨le_rfl,Nat.zero_le n⟩)
  have up : A n ≤ A j := hmax n (mem_Icc.mpr ⟨Nat.zero_le n,le_rfl⟩)
  have hbudget := excursion_budget (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 h₀ hT mono drop
  have himage : S.image A ⊆ Ico (A i) (A 0) ∪ Ioc (A n) (A j) := by
    intro y hy
    rcases mem_image.mp hy with ⟨t,ht,rfl⟩
    have hint := mem_Ioo.mp (hsub ht)
    have hs : t ∈ Icc 0 n := mem_Icc.mpr ⟨hint.1.le,hint.2.le⟩
    simp only [S, lowTimes, highTimes, mem_union, mem_filter] at ht
    rcases ht with hl | hh
    · exact mem_union_left _ (mem_Ico.mpr ⟨hmin t hs,by omega⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hmax t hs⟩)
  have hcards := (card_le_card himage).trans (card_union_le _ _)
  have h1 := Int.card_Ico_of_le (A i) (A 0) lo
  have h2 := Int.card_Ioc_of_le (A n) (A j) up
  omega

/-- The two-jump counting inequality in prefix-path coordinates, including both constants. -/
theorem prefix_residual {A down : ℕ → ℤ} {n r : ℕ} {D : ℤ}
    (step : ∀ i < n, A (i+1) - A i ≤ 1 ∧ A i - A (i+1) ≤ 1)
    (hn : 2*r+4 ≤ n) (hstart : A 0 = 0) (hfinish : A n = (n : ℤ)-2*D)
    (hd₀ : down 0 = 0) (hdn : down n = D)
    (mono : Monotone down)
    (drop : ∀ a b : ℕ, a ≤ b → A a - A b ≤ down b - down a) :
    let u := (r : ℤ)-D
    let v := (n : ℤ)-r-D
    (lowTimes A n u).card + (highTimes A n v).card +
        (if 0 ≤ u then 1 else 0) + (if v ≤ 0 then 1 else 0) ≤
      r+1+(pairs A n (u+1)).card := by
  intro u v
  have gap : v-u = (n : ℤ)-2*r := by dsimp [u,v]; ring
  have ht : A n = u+v := by dsimp [u,v]; omega
  by_cases hu : 0 ≤ u
  · rw [if_pos hu, if_neg (show ¬ v ≤ 0 by omega),add_zero]
    exact rising_residual step hn gap hstart ht hu (by omega) (by omega)
  · by_cases hv : v ≤ 0
    · rw [if_neg hu,if_pos hv,add_zero]
      let A' (t : ℕ) := -A t
      have step' : ∀ i < n, A' (i+1)-A' i ≤ 1 ∧ A' i-A' (i+1) ≤ 1 := by
        intro i hi
        have h := step i hi
        dsimp [A']
        omega
      have hc := rising_residual (A := A') (u := -v) (v := -u) (d := -u-1)
        step' hn (by omega) (by simp [A',hstart]) (by dsimp [A']; omega)
        (by omega) (by dsimp [u,v] at *; omega) (by omega)
      have he1 : lowTimes A' n (-v) = highTimes A n v := by
        ext t
        simp [lowTimes,highTimes,A']
      have he2 : highTimes A' n (-u) = lowTimes A n u := by
        ext t
        simp [lowTimes,highTimes,A']
      have he3 : pairs A' n (-u-1) = pairs A n (u+1) := by
        ext p
        simp only [pairs, mem_filter, A']
        constructor <;> intro h <;> exact ⟨h.1,h.2.1,by have := h.2.2; omega⟩
      rw [he1,he2,he3] at hc
      omega
    · rw [if_neg hu,if_neg hv,add_zero,add_zero]
      by_cases he : u = -1
      · have hT : A 0 ≤ A n := by omega
        have hD : down n = (r : ℤ)+1 := by dsimp [u] at he; omega
        have eq1 : A 0-1 = u := by omega
        have eq2 : A n+1 = v := by omega
        have eq3 : u+1 = 0 := by omega
        rw [eq3]
        simpa only [eq1,eq2] using equal_residual (A := A) hT hd₀ hD mono drop
      · have hd : 1 ≤ -u-1 := by omega
        have hc := falling_residual step hn gap hd (by omega) (by omega)
        rw [show -(-u-1) = u+1 by omega] at hc
        omega

private def prefixZeros (z : ℕ → Bool) (t : ℕ) : ℤ :=
  ∑ i ∈ range t, if z i then 0 else 1

private def prefixHeight (z : ℕ → Bool) (t : ℕ) : ℤ :=
  (t : ℤ) - 2 * prefixZeros z t

/-- The path inequality specialized to the prefix path of a binary center. -/
theorem binary_prefix_residual (z : ℕ → Bool) (n r : ℕ) (hn : 2*r+4 ≤ n) :
    let A := prefixHeight z
    let D := prefixZeros z n
    let u := (r : ℤ)-D
    let v := (n : ℤ)-r-D
    (lowTimes A n u).card + (highTimes A n v).card +
        (if 0 ≤ u then 1 else 0) + (if v ≤ 0 then 1 else 0) ≤
      r+1+(pairs A n (u+1)).card := by
  have hsucc (i : ℕ) : prefixZeros z (i+1) =
      prefixZeros z i + (if z i then 0 else 1) := by
    simp only [prefixZeros,sum_range_succ]
  have steps : ∀ i < n, prefixHeight z (i+1) - prefixHeight z i ≤ 1 ∧
      prefixHeight z i - prefixHeight z (i+1) ≤ 1 := by
    intro i _
    unfold prefixHeight
    rw [hsucc]
    cases hz : z i <;> simp [hz] <;> omega
  have mono : Monotone (prefixZeros z) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hsucc]
    cases hz : z i <;> simp [hz]
  have mono' : Monotone (fun i : ℕ => (i : ℤ) - prefixZeros z i) := by
    apply monotone_nat_of_le_succ
    intro i
    dsimp
    rw [hsucc]
    cases hz : z i <;> simp [hz] <;> omega
  refine prefix_residual steps hn (by simp [prefixHeight,prefixZeros]) rfl
    (by simp [prefixZeros]) rfl mono ?_
  intro a b hab
  have h := mono' hab
  dsimp at h
  unfold prefixHeight
  omega


end HammingK2Walk

namespace HammingK2Intervals

open Finset HammingK2Walk

private def intervalWord (n a b : ℕ) (i : Fin n) : Bool :=
  if a ≤ i.val ∧ i.val < b then false else true

private theorem prefixHeight_sum (z : ℕ → Bool) (t : ℕ) :
    prefixHeight z t = ∑ i ∈ range t, (if z i then (1 : ℤ) else -1) := by
  induction t with
  | zero => simp [prefixHeight,prefixZeros]
  | succ t ih =>
    rw [sum_range_succ, ← ih]
    unfold prefixHeight prefixZeros
    rw [sum_range_succ]
    cases z t <;> simp <;> ring

private theorem hammingDist_sum {n : ℕ} (x y : Fin n → Bool) :
    (hammingDist x y : ℤ) = ∑ i : Fin n, if x i ≠ y i then (1 : ℤ) else 0 := by
  classical
  rw [← sum_filter]
  simp [hammingDist]

/-- Changing an all-ones word to zero on a half-open interval adds exactly
the change in the signed prefix path to its Hamming distance. -/
theorem interval_distance {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (z : ℕ → Bool) :
    (hammingDist (intervalWord n a b) (fun i => z i.val) : ℤ) =
      prefixZeros z n + prefixHeight z b - prefixHeight z a := by
  classical
  let sign (i : ℕ) : ℤ := if z i then 1 else -1
  let base (i : ℕ) : ℤ := if z i then 0 else 1
  have hi (i : ℕ) : (if (if a ≤ i ∧ i < b then false else true) ≠ z i then (1 : ℤ) else 0) =
      base i + (if a ≤ i ∧ i < b then sign i else 0) := by
    by_cases h : a ≤ i ∧ i < b <;> cases hz : z i <;> simp [h,base,sign,hz]
  have hset : (range n).filter (fun i => a ≤ i ∧ i < b) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [hammingDist_sum]
  have hsum : (∑ i : Fin n, if intervalWord n a b i ≠ z i.val then (1 : ℤ) else 0) =
      ∑ i : Fin n, (base i.val + if a ≤ i.val ∧ i.val < b then sign i.val else 0) := by
    apply sum_congr rfl
    intro i _
    exact hi i.val
  rw [hsum, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => base i + if a ≤ i ∧ i < b then sign i else 0)]
  rw [sum_add_distrib, ← sum_filter, hset, sum_Ico_eq_sub _ hab]
  simp only [prefixHeight_sum]
  unfold prefixZeros base sign
  ring

/-- A nonempty zero interval determines both its endpoints. -/
theorem endpoints_unique {n a b c d : ℕ}
    (hab : a < b) (hbn : b ≤ n) (hcd : c < d) (hdn : d ≤ n)
    (he : intervalWord n a b = intervalWord n c d) : a = c ∧ b = d := by
  have amin := congrFun he ⟨a, by omega⟩
  have cmin := congrFun he ⟨c, by omega⟩
  simp only [intervalWord, le_refl, true_and, hab, hcd, if_true,
    Bool.false_eq] at amin cmin
  have h₁ : c ≤ a ∧ a < d := by
    by_contra h
    simp [h] at amin
  have h₂ : a ≤ c ∧ c < b := by
    by_contra h
    simp [h] at cmin
  have ea : a = c := le_antisymm h₂.1 h₁.1
  refine ⟨ea, le_antisymm ?_ ?_⟩
  · by_contra! hh
    have h := congrFun he ⟨d,by omega⟩
    simp [intervalWord,ea,hcd.le,hh] at h
  · by_contra! hh
    have h := congrFun he ⟨b,by omega⟩
    simp [intervalWord,← ea,hab.le,hh] at h

/-- Along an interior edge, this word changes precisely at its two interval endpoints. -/
theorem interval_changes {n a b : ℕ} (hab : a < b) (i : Fin n) :
    intervalWord (n+1) a b i.castSucc ≠ intervalWord (n+1) a b i.succ ↔
      i.val+1 = a ∨ i.val+1 = b := by
  change (if a ≤ i.val ∧ i.val < b then false else true) ≠
      (if a ≤ i.val+1 ∧ i.val+1 < b then false else true) ↔ _
  by_cases h₁ : a ≤ i.val ∧ i.val < b <;>
    by_cases h₂ : a ≤ i.val+1 ∧ i.val+1 < b <;> simp [h₁,h₂] <;> omega

private abbrev jumpEdges {n : ℕ} (x : Fin (n+1) → Bool) : Finset (Fin n) :=
  univ.filter (fun i => x i.castSucc ≠ x i.succ)

private theorem interval_edges {n : ℕ} (u v : Fin n) (h : u.val < v.val) :
    jumpEdges (intervalWord (n+1) (u.val+1) (v.val+1)) = {u,v} := by
  ext i
  simp only [jumpEdges, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  rw [interval_changes (Nat.succ_lt_succ h)]
  constructor
  · rintro (hu | hv)
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem same_edges {n : ℕ} (x y : Fin (n+1) → Bool)
    (hx : x 0 = true) (hy : y 0 = true) (he : jumpEdges x = jumpEdges y) : x = y := by
  have hd : HammingEdgeBijection.decode x = HammingEdgeBijection.decode y := by
    ext i
    have hi := Finset.ext_iff.mp he i
    simp only [jumpEdges, mem_filter, mem_univ, true_and] at hi
    simp only [HammingEdgeBijection.decode, mem_filter, mem_univ, true_and]
    tauto
  rw [← HammingEdgeBijection.encode_decode x hx, ← HammingEdgeBijection.encode_decode y hy,
    hd]

/-- Any two-jump word with initial bit one has precisely an interior zero interval. -/
theorem two_jumps_interval {n : ℕ} (x : Fin (n+1) → Bool)
    (hx : x 0 = true) (hj : HammingEdgeBijection.jumps x = 2) :
    ∃ a b, 0 < a ∧ a < b ∧ b < n+1 ∧ x = intervalWord (n+1) a b := by
  classical
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (show (jumpEdges x).card = 2 from hj)
  have finish (l j : Fin n) (h : l.val < j.val) (hh : jumpEdges x = {l,j}) :
      ∃ a b, 0 < a ∧ a < b ∧ b < n+1 ∧ x = intervalWord (n+1) a b := by
    refine ⟨l.val+1,j.val+1,by omega, by omega, Nat.succ_lt_succ j.isLt,?_⟩
    exact same_edges x _ hx (by simp [intervalWord]) (hh.trans (interval_edges l j h).symm)
  rcases lt_or_gt_of_ne (fun h : u.val = v.val => huv (Fin.ext h)) with hl | hr
  · exact finish u v hl he
  · exact finish v u hr (he.trans (by ext i; simp [or_comm]))

/-- The two-jump anchored boundary cardinality is exactly the walk pair cardinality. -/
theorem anchored_boundary_count (n r : ℕ) (z : ℕ → Bool) :
    (univ.filter (fun x : Fin (n+1) → Bool =>
      (HammingEdgeBijection.jumps x = 2 ∧ hammingDist x (fun i => z i.val) = r+1) ∧ x 0 = true)).card =
      (pairs (prefixHeight z) (n+1) ((r : ℤ) + 1 - prefixZeros z (n+1))).card := by
  classical
  symm
  refine card_bij (fun (p : ℕ × ℕ) _ => intervalWord (n+1) p.1 p.2) ?_ ?_ ?_
  · intro p hp
    simp only [pairs,mem_filter,mem_product,mem_Ioo] at hp
    have hu : p.1-1 < n := by omega
    have hv : p.2-1 < n := by omega
    let u : Fin n := ⟨p.1-1,hu⟩
    let v : Fin n := ⟨p.2-1,hv⟩
    have huv : u.val < v.val := by dsimp [u,v]; omega
    have h1 : u.val+1 = p.1 := by dsimp [u]; omega
    have h2 : v.val+1 = p.2 := by dsimp [v]; omega
    have he := interval_edges u v huv
    rw [h1,h2] at he
    have hne : u ≠ v := fun h => (ne_of_lt huv) (congrArg Fin.val h)
    have hc : HammingEdgeBijection.jumps (intervalWord (n+1) p.1 p.2) = 2 := by
      change (jumpEdges _).card = _
      exact card_eq_two.mpr ⟨u,v,hne,he⟩
    have hd := interval_distance hp.2.1.le hp.1.2.2.le z
    refine mem_filter.mpr ⟨mem_univ _,⟨hc,by omega⟩,?_⟩
    simp [intervalWord, show ¬ p.1 ≤ 0 by omega]
  · intro p hp q hq he
    simp only [pairs,mem_filter,mem_product,mem_Ioo] at hp hq
    obtain ⟨h1,h2⟩ := endpoints_unique hp.2.1 hp.1.2.2.le hq.2.1 hq.1.2.2.le he
    exact Prod.ext h1 h2
  · intro x hx
    have hx := (mem_filter.mp hx).2
    obtain ⟨a,b,ha,hab,hb,he⟩ := two_jumps_interval x hx.2 hx.1.1
    have hd := interval_distance hab.le hb.le z
    rw [he] at hx
    refine ⟨(a,b), ?_, he.symm⟩
    simp only [pairs,mem_filter,mem_product,mem_Ioo]
    exact ⟨⟨⟨ha,by omega⟩,⟨by omega,hb⟩⟩, hab, by omega⟩

private def oneWord (n t : ℕ) (b : Bool) (i : Fin n) : Bool :=
  if i.val < t then b else !b

private theorem one_start {n t : ℕ} (ht : 0 < t) (b : Bool) :
    oneWord (n+1) t b 0 = b := by
  change (if 0 < t then b else !b) = b
  exact if_pos ht

private theorem one_edges {n t : ℕ} (b : Bool) (i : Fin n) :
    oneWord (n+1) t b i.castSucc ≠ oneWord (n+1) t b i.succ ↔ i.val+1 = t := by
  change (if i.val < t then b else !b) ≠ (if i.val+1 < t then b else !b) ↔ _
  by_cases hl : i.val < t <;> by_cases hr : i.val+1 < t <;> cases b <;> simp [hl,hr] <;> omega

private theorem arbitrary_same_edges {n : ℕ} (x y : Fin (n+1) → Bool)
    (hxy : x 0 = y 0) (he : jumpEdges x = jumpEdges y) : x = y := by
  by_cases h : x 0 = true
  · exact same_edges x y h (hxy.symm.trans h) he
  · have hx : x 0 = false := (Bool.not_eq_true _).mp h
    have hy : y 0 = false := hxy.symm.trans hx
    let x' : Fin (n+1) → Bool := fun i => !(x i)
    let y' : Fin (n+1) → Bool := fun i => !(y i)
    have hflip (w : Fin (n+1) → Bool) : jumpEdges (fun i => !(w i)) = jumpEdges w := by
      ext i
      simp only [jumpEdges, mem_filter, mem_univ, true_and]
      cases w i.castSucc <;> cases w i.succ <;> decide
    have he' : jumpEdges x' = jumpEdges y' :=
      (hflip x).trans (he.trans (hflip y).symm)
    have hh := same_edges x' y' (by simp [x',hx]) (by simp [y',hy]) he'
    funext i
    exact Bool.not_inj (congrFun hh i)

private theorem one_word_exists {n : ℕ} (x : Fin (n+1) → Bool)
    (hj : HammingEdgeBijection.jumps x ≤ 1) :
    ∃ t, 0 < t ∧ t ≤ n+1 ∧ x = oneWord (n+1) t (x 0) := by
  classical
  change (jumpEdges x).card ≤ 1 at hj
  by_cases hz : (jumpEdges x).card = 0
  · refine ⟨n+1,by omega,le_rfl,?_⟩
    apply arbitrary_same_edges
    · exact (one_start (by omega) _).symm
    rw [card_eq_zero.mp hz]
    ext i
    simp [jumpEdges,one_edges,ne_of_lt i.isLt]
  · obtain ⟨i,he⟩ := card_eq_one.mp (show (jumpEdges x).card = 1 by omega)
    refine ⟨i.val+1,by omega,by have := i.isLt; omega,?_⟩
    apply arbitrary_same_edges
    · exact (one_start (by omega) _).symm
    rw [he]
    ext j
    simp only [jumpEdges,mem_filter,mem_univ,true_and,mem_singleton,one_edges]
    constructor
    · rintro rfl
      rfl
    · intro h
      exact Fin.ext (by omega)

private theorem one_word_unique {n t u : ℕ} {b c : Bool}
    (ht : 0 < t) (hu : 0 < u) (htn : t ≤ n+1) (hun : u ≤ n+1)
    (h : oneWord (n+1) t b = oneWord (n+1) u c) : t = u ∧ b = c := by
  have hbc : b = c := by
    have he := congrFun h 0
    rwa [one_start ht, one_start hu] at he
  refine ⟨le_antisymm ?_ ?_, hbc⟩
  · by_contra! hu'
    have he := congrFun h (⟨u, by omega⟩ : Fin (n+1))
    simp [oneWord, hu', hbc] at he
  · by_contra! ht'
    have he := congrFun h (⟨t,by omega⟩ : Fin (n+1))
    simp [oneWord,ht',hbc] at he

private theorem one_word_jumps {n t : ℕ} (ht : 0 < t) (b : Bool) :
    HammingEdgeBijection.jumps (oneWord (n+1) t b) ≤ 1 := by
  classical
  change (jumpEdges _).card ≤ 1
  apply card_le_one.mpr
  intro i hi j hj
  simp only [jumpEdges, mem_filter, mem_univ, true_and, one_edges] at hi hj
  exact Fin.ext (by omega)

private theorem one_prefix_distance {n t : ℕ} (htn : t ≤ n) (z : ℕ → Bool) :
    (hammingDist (oneWord n t false) (fun i => z i.val) : ℤ) =
      prefixZeros z n + prefixHeight z t := by
  have he : oneWord n t false = intervalWord n 0 t := by
    funext i
    simp [oneWord,intervalWord]
  rw [he, interval_distance (Nat.zero_le _) htn, prefixHeight, prefixZeros]
  simp [HammingK2Walk.prefixHeight,HammingK2Walk.prefixZeros]

private theorem one_suffix_distance {n t : ℕ} (htn : t ≤ n) (z : ℕ → Bool) :
    (hammingDist (oneWord n t true) (fun i => z i.val) : ℤ) =
      prefixZeros z n + prefixHeight z n - prefixHeight z t := by
  have he : oneWord n t true = intervalWord n t n := by
    funext i
    by_cases h : i.val < t <;> simp [oneWord,intervalWord,h,i.isLt,Nat.not_le_of_lt,Nat.le_of_not_lt]
  rw [he, interval_distance htn le_rfl]

private theorem one_orientation_count (n r : ℕ) (z : ℕ → Bool) (b : Bool) :
    (univ.filter (fun x : Fin (n+1) → Bool => HammingEdgeBijection.jumps x ≤ 1 ∧
      hammingDist x (fun i => z i.val) ≤ r ∧ x 0 = b)).card =
    ((Ioo 0 (n+1)).filter (fun t =>
      hammingDist (oneWord (n+1) t b) (fun i => z i.val) ≤ r)).card +
    (if hammingDist (oneWord (n+1) (n+1) b) (fun i => z i.val) ≤ r then 1 else 0) := by
  classical
  let P (t : ℕ) := hammingDist (oneWord (n+1) t b) (fun i => z i.val) ≤ r
  have hcard :
      (univ.filter (fun x : Fin (n+1) → Bool => HammingEdgeBijection.jumps x ≤ 1 ∧
        hammingDist x (fun i => z i.val) ≤ r ∧ x 0 = b)).card =
      ((Icc 1 (n+1)).filter P).card := by
    symm
    refine card_bij (fun t _ => oneWord (n+1) t b) ?_ ?_ ?_
    · intro t ht
      have ⟨ht,hd⟩ := mem_filter.mp ht
      have h := (mem_Icc.mp ht).1
      exact mem_filter.mpr ⟨mem_univ _,one_word_jumps h b,hd,one_start h b⟩
    · intro t ht u hu h
      have h1 := mem_Icc.mp (mem_filter.mp ht).1
      have h2 := mem_Icc.mp (mem_filter.mp hu).1
      exact (one_word_unique h1.1 h2.1 h1.2 h2.2 h).1
    · intro x hx
      obtain ⟨hj,hd,hb⟩ := (mem_filter.mp hx).2
      obtain ⟨t,ht,hn,he⟩ := one_word_exists x hj
      rw [hb] at he
      refine ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,hn⟩,?_⟩,he.symm⟩
      simpa only [P,← he] using hd
  rw [hcard]
  have he : Icc 1 (n+1) = insert (n+1) (Ioo 0 (n+1)) := by
    ext t
    simp only [mem_Icc,mem_insert,mem_Ioo]
    omega
  rw [he, filter_insert]
  by_cases h : P (n+1)
  · have hn : n+1 ∉ (Ioo 0 (n+1)).filter P := by simp
    simpa only [h, if_true, P] using (card_insert_of_notMem hn)
  · have hh : ¬ hammingDist (oneWord (n+1) (n+1) b) (fun i => z i.val) ≤ r := h
    rw [if_neg h,if_neg hh,add_zero]

/-- The Hamming ball volume cut off at one jump is the two walk tails plus the constants. -/
theorem one_jump_count (n r : ℕ) (z : ℕ → Bool) :
    let u := (r : ℤ)-prefixZeros z (n+1)
    let v := (n+1 : ℤ)-r-prefixZeros z (n+1)
    (univ.filter (fun x : Fin (n+1) → Bool => HammingEdgeBijection.jumps x ≤ 1 ∧
      hammingDist x (fun i => z i.val) ≤ r)).card =
      (lowTimes (prefixHeight z) (n+1) u).card + (highTimes (prefixHeight z) (n+1) v).card +
      (if 0 ≤ u then 1 else 0) + (if v ≤ 0 then 1 else 0) := by
  classical
  let S := (univ : Finset (Fin (n+1) → Bool)).filter fun x =>
    HammingEdgeBijection.jumps x ≤ 1 ∧ hammingDist x (fun i => z i.val) ≤ r
  have hsplit :
      (S.filter (fun x => x 0 = false)).card + (S.filter (fun x => x 0 = true)).card = S.card := by
    simpa only [Bool.not_eq_false] using card_filter_add_card_filter_not (s := S) (fun x => x 0 = false)
  have hs (b : Bool) : S.filter (fun x => x 0 = b) =
      univ.filter (fun x : Fin (n+1) → Bool => HammingEdgeBijection.jumps x ≤ 1 ∧
        hammingDist x (fun i => z i.val) ≤ r ∧ x 0 = b) := by
    rw [filter_filter]
    congr 1
    funext x
    exact propext and_assoc
  rw [hs false,hs true, one_orientation_count,one_orientation_count] at hsplit
  have hlow : (Ioo 0 (n+1)).filter (fun t =>
      hammingDist (oneWord (n+1) t false) (fun i => z i.val) ≤ r) =
      lowTimes (prefixHeight z) (n+1) ((r : ℤ)-prefixZeros z (n+1)) := by
    ext t
    simp only [lowTimes,mem_filter]
    constructor <;> rintro ⟨ht,hr⟩
    · have he := one_prefix_distance (mem_Ioo.mp ht).2.le z
      exact ⟨ht,by omega⟩
    · have he := one_prefix_distance (mem_Ioo.mp ht).2.le z
      exact ⟨ht,by omega⟩
  have hhigh : (Ioo 0 (n+1)).filter (fun t =>
      hammingDist (oneWord (n+1) t true) (fun i => z i.val) ≤ r) =
      highTimes (prefixHeight z) (n+1) ((n+1 : ℤ)-r-prefixZeros z (n+1)) := by
    ext t
    simp only [highTimes,mem_filter]
    constructor <;> rintro ⟨ht,hr⟩
    · have he := one_suffix_distance (mem_Ioo.mp ht).2.le z
      unfold prefixHeight at he ⊢
      exact ⟨ht,by omega⟩
    · have he := one_suffix_distance (mem_Ioo.mp ht).2.le z
      unfold prefixHeight at he hr
      exact ⟨ht,by omega⟩
  have hf : hammingDist (oneWord (n+1) (n+1) false) (fun i => z i.val) ≤ r ↔
      (n+1 : ℤ)-r-prefixZeros z (n+1) ≤ 0 := by
    have he := one_prefix_distance (le_rfl (a := n+1)) z
    unfold prefixHeight at he
    omega
  have ht : hammingDist (oneWord (n+1) (n+1) true) (fun i => z i.val) ≤ r ↔
      0 ≤ (r : ℤ)-prefixZeros z (n+1) := by
    have he := one_suffix_distance (le_rfl (a := n+1)) z
    omega
  rw [hlow,hhigh] at hsplit
  simp only [hf,ht] at hsplit
  dsimp only
  change S.card = _
  omega

/-- Exact two-jump residual for every binary center. -/
theorem low_volume_bound (n r : ℕ) (z : ℕ → Bool) (hn : 2*r+4 ≤ n+1) :
    (univ.filter (fun x : Fin (n+1) → Bool => HammingEdgeBijection.jumps x ≤ 1 ∧
      hammingDist x (fun i => z i.val) ≤ r)).card ≤ r+1 +
    (univ.filter (fun x : Fin (n+1) → Bool =>
      (HammingEdgeBijection.jumps x = 2 ∧ hammingDist x (fun i => z i.val) = r+1) ∧ x 0 = true)).card := by
  rw [one_jump_count, anchored_boundary_count]
  have h := binary_prefix_residual z (n+1) r hn
  dsimp only at h ⊢
  have he : (r : ℤ) - prefixZeros z (n+1) + 1 = (r : ℤ) + 1 - prefixZeros z (n+1) := by ring
  rw [← he]
  convert h using 2 <;> push_cast <;> try rfl

/-- A binary Hamming ball is indexed by subsets of the coordinates of size at most r. -/
theorem ball_card (n r : ℕ) (z : Fin n → Bool) :
    (univ.filter (fun x : Fin n → Bool => hammingDist x z ≤ r)).card =
      ∑ j ∈ range (r+1), n.choose j := by
  classical
  let flip (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then !(z i) else z i
  have hneq (S : Finset (Fin n)) (i : Fin n) : flip S i ≠ z i ↔ i ∈ S := by
    by_cases hi : i ∈ S <;> cases hz : z i <;> simp [flip,hi,hz]
  have hmatch (S : Finset (Fin n)) :
      (univ.filter (fun i => flip S i ≠ z i)) = S := by
    ext i
    simpa only [mem_filter,mem_univ,true_and] using hneq S i
  let U := (range (r+1)).biUnion fun j => (univ : Finset (Fin n)).powersetCard j
  have hU (S : Finset (Fin n)) : S ∈ U ↔ S.card ≤ r := by
    simp only [U,mem_biUnion,mem_range,mem_powersetCard,subset_univ,true_and]
    exact ⟨by rintro ⟨a,ha,rfl⟩; omega, fun h => ⟨S.card,by omega,rfl⟩⟩
  have he : U.card =
      (univ.filter (fun x : Fin n → Bool => hammingDist x z ≤ r)).card := by
    refine card_bij (fun S _ => flip S) ?_ ?_ ?_
    · intro S hS
      exact mem_filter.mpr ⟨mem_univ _,by unfold hammingDist; rw [hmatch]; exact (hU _).mp hS⟩
    · intro S _ T _ he
      rw [← hmatch S, ← hmatch T, he]
    · intro x hx
      let S := univ.filter fun i : Fin n => x i ≠ z i
      refine ⟨S,(hU S).mpr (mem_filter.mp hx).2,?_⟩
      funext i
      by_cases hi : x i = z i
      · simp [flip,S,hi]
      · cases hx' : x i <;> cases hz : z i <;> simp_all [flip,S]
  rw [← he]
  unfold U
  rw [card_biUnion]
  · simp [card_powersetCard]
  · intro a _ b _ hab
    change Disjoint ((univ : Finset (Fin n)).powersetCard a) (univ.powersetCard b)
    rw [disjoint_left]
    intro S ha hb
    exact hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)


end HammingK2Intervals

open Finset HammingFinBridge

namespace HammingK2Exact

theorem high_plus_boundary (n r : ℕ) (z : Fin (n+1) → Bool) (hn : 2*r+4 ≤ n+1) :
    (∑ j ∈ range (r+1), (n+1).choose j) ≤ r+1 +
      (univ.filter (fun x : Fin (n+1) → Bool => 2 ≤ HammingEdgeBijection.jumps x ∧
        hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (n+1) → Bool =>
        (HammingEdgeBijection.jumps x = 2 ∧ hammingDist x z = r+1) ∧ x 0 = true)).card := by
  let extend (i : ℕ) : Bool := if h : i < n+1 then z ⟨i,h⟩ else false
  have he : (fun i : Fin (n+1) => extend i.val) = z := by
    funext i
    simp only [extend,dif_pos i.isLt]
  have h := HammingK2Intervals.low_volume_bound n r extend hn
  rw [he] at h
  let ball := (univ : Finset (Fin (n+1) → Bool)).filter (fun x => hammingDist x z ≤ r)
  have hpart :
      (univ.filter (fun x : Fin (n+1) → Bool => HammingEdgeBijection.jumps x ≤ 1 ∧
        hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (n+1) → Bool => 2 ≤ HammingEdgeBijection.jumps x ∧
        hammingDist x z ≤ r)).card = ball.card := by
    have ha := card_filter_add_card_filter_not (s := ball)
      (fun x => HammingEdgeBijection.jumps x ≤ 1)
    simpa only [ball,filter_filter,not_le,Nat.succ_le_iff, and_comm] using ha
  have hb := HammingK2Intervals.ball_card (n+1) r z
  change ball.card = _ at hb
  omega

theorem fin_high_plus_boundary (n r : ℕ) (z : Fin (n+1) → Fin 2) (hn : 2*r+4 ≤ n+1) :
    (∑ j ∈ range (r+1), (n+1).choose j) ≤ r+1 +
      (univ.filter (fun x : Fin (n+1) → Fin 2 => 2 ≤ OMA.S_mo_491521.jumps x ∧
        hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (n+1) → Fin 2 =>
        (OMA.S_mo_491521.jumps x = 2 ∧ hammingDist x z = r+1) ∧ x 0 = 1)).card := by
  have h := high_plus_boundary n r (asBool z) hn
  have h1 := count_asBool (n := n+1) (fun x =>
    2 ≤ HammingEdgeBijection.jumps x ∧ hammingDist x (asBool z) ≤ r)
  have h2 := count_asBool (n := n+1) (fun x =>
    (HammingEdgeBijection.jumps x = 2 ∧ hammingDist x (asBool z) = r+1) ∧ x 0 = true)
  have hf (x : Fin (n+1) → Fin 2) : asBool x 0 = true ↔ x 0 = 1 := by
    change finTwoEquiv (x 0) = finTwoEquiv 1 ↔ _
    exact finTwoEquiv.apply_eq_iff_eq
  simp only [jumps_asBool,dist_asBool,hf] at h1 h2
  rw [← h1, ← h2] at h
  exact h

end HammingK2Exact

namespace HammingK2BothDensities

open HammingEdgeBijection HammingFinBridge OMA.S_mo_491521

private def flip {n : ℕ} (w : Fin n → Fin 2) : Fin n → Fin 2 := fun i => 1 - w i

private theorem flip_bit (x : Fin 2) : 1 - (1 - x) = x := by fin_cases x <;> decide

private theorem flip_ne (x y : Fin 2) : 1 - x ≠ 1 - y ↔ x ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem flip_invol {n : ℕ} (w : Fin n → Fin 2) : flip (flip w) = w := by
  funext i
  exact flip_bit (w i)

private theorem flip_jumps {n : ℕ} (w : Fin n → Fin 2) :
    OMA.S_mo_491521.jumps (flip w) = OMA.S_mo_491521.jumps w := by
  simp only [OMA.S_mo_491521.jumps, flip, flip_ne]

private theorem flip_dist {n : ℕ} (x y : Fin n → Fin 2) :
    hammingDist (flip x) (flip y) = hammingDist x y := by
  simp only [hammingDist, flip, flip_ne]

private theorem flip_anchor (x b : Fin 2) : 1 - x ≠ b ↔ x ≠ 1 - b := by
  fin_cases x <;> fin_cases b <;> decide

private theorem image_count {n : ℕ} (P : (Fin n → Fin 2) → Prop) [DecidablePred P] :
    (univ.filter (fun x => P (flip x))).card = (univ.filter P).card := by
  refine card_bij (fun x _ => flip x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    rw [← flip_invol x, ← flip_invol y, h]
  · intro x hx
    refine ⟨flip x, ?_, flip_invol x⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa [flip_invol] using (mem_filter.mp hx).2⟩

private theorem low_one {n r : ℕ} (z : Fin (n+1) → Fin 2) (hn : 2*r+4 ≤ n+1) :
    volume (n+1) 1 r z ≤ r+1 +
      (univ.filter (fun x : Fin (n+1) → Fin 2 =>
        hammingDist x z = r+1 ∧ OMA.S_mo_491521.jumps x = 2 ∧ x 0 = 1)).card := by
  have h := HammingK2Intervals.low_volume_bound n r
    (fun i => if h : i < n+1 then asBool z ⟨i,h⟩ else false) hn
  have he (i : Fin (n+1)) :
      (if h : i.val < n+1 then asBool z ⟨i.val,h⟩ else false) = asBool z i := by
    simp [i.isLt]
  simp only [he] at h
  have h1 := count_asBool (n := n+1) (fun x =>
    HammingEdgeBijection.jumps x ≤ 1 ∧ hammingDist x (asBool z) ≤ r)
  have h2 := count_asBool (n := n+1) (fun x =>
    (HammingEdgeBijection.jumps x = 2 ∧ hammingDist x (asBool z) = r+1) ∧ x 0 = true)
  have hf (x : Fin (n+1) → Fin 2) : asBool x 0 = true ↔ x 0 = 1 := by
    change finTwoEquiv (x 0) = finTwoEquiv 1 ↔ _
    exact finTwoEquiv.apply_eq_iff_eq
  simp only [jumps_asBool, dist_asBool, hf] at h1 h2
  rw [← h1, ← h2] at h
  simpa only [volume, and_assoc, and_left_comm] using h

theorem cutoff_two_all_anchors {n r : ℕ} (z : Fin (n+1) → Fin 2) (b : Fin 2)
    (hn : 2*r+4 ≤ n+1) :
    volume (n+1) 1 r z ≤ r+1 +
      (univ.filter (fun x : Fin (n+1) → Fin 2 =>
        hammingDist x z = r+1 ∧ OMA.S_mo_491521.jumps x = 2 ∧ x 0 ≠ b)).card := by
  have hz (x : Fin 2) : x ≠ 0 ↔ x = 1 := by fin_cases x <;> decide
  have hcase : b = 0 ∨ b = 1 := by fin_cases b <;> decide
  rcases hcase with rfl | rfl
  · simpa only [hz] using low_one z hn
  · have hv : volume (n+1) 1 r (flip z) = volume (n+1) 1 r z := by
      unfold volume
      rw [← image_count (fun x => OMA.S_mo_491521.jumps x ≤ 1 ∧ hammingDist x (flip z) ≤ r)]
      simp only [flip_jumps,flip_dist]
    have hb : (univ.filter (fun x : Fin (n+1) → Fin 2 =>
          hammingDist x (flip z) = r+1 ∧ OMA.S_mo_491521.jumps x = 2 ∧ x 0 = 1)).card =
        (univ.filter (fun x : Fin (n+1) → Fin 2 =>
          hammingDist x z = r+1 ∧ OMA.S_mo_491521.jumps x = 2 ∧ x 0 ≠ 1)).card := by
      rw [← image_count (fun x => hammingDist x (flip z) = r+1 ∧ OMA.S_mo_491521.jumps x = 2 ∧ x 0 = 1)]
      have he (x : Fin 2) : 1 - x = 1 ↔ x ≠ 1 := by fin_cases x <;> decide
      simp only [flip_dist,flip_jumps, show ∀ x : Fin (n+1) → Fin 2, flip x 0 = 1 - x 0 from fun _ => rfl, he]
    simpa only [hv,hb] using low_one (flip z) hn

end HammingK2BothDensities

/-!
The cutoff-three counting comparison is adapted from @para1lel's Lean proof
in https://github.com/lefttosolve2/open-math-agents/pull/227400.
The count equivalence and binary complement transfer extend it to both
anchors of the sparse branch.
-/
section
/-!
For three jumps the allowance is (r+1)^2. Low words have at most two
circular cut positions, and anchored shell words have three internal cuts.
At each removed cut, two unit walks compare the counts of these pairs and
triples. Deleting two opposite steps reduces the radius by one, and the
combined charge is at most 2*r+1. The four-jump and higher cases remain.
-/

open Finset

namespace HammingThree

private structure Walk where
  height : ℕ → ℤ
  len : ℕ
  last : ℕ
  start : height 0 = 0
  step : ∀ i < len, height (i+1) = height i + 1 ∨ height (i+1) = height i - 1
  last_le : last ≤ len
  len_le : len ≤ last + 1

private def Walk.up (w : Walk) : ℕ := ((range w.len).filter (fun i => w.height (i+1) = w.height i + 1)).card

private def Walk.down (w : Walk) : ℕ := ((range w.len).filter (fun i => w.height (i+1) = w.height i - 1)).card

private def Walk.lastHeight (w : Walk) : ℤ := w.height w.len

private abbrev Vertex := Bool × ℕ

private def vertices (w : Bool → Walk) : Finset Vertex :=
  ((univ : Finset Bool) ×ˢ Icc 1 (max (w false).last (w true).last)).filter
    (fun v => v.2 ≤ (w v.1).last)

private def level (w : Bool → Walk) (v : Vertex) : ℤ := (w v.1).height v.2

private def cutUpper (w : Bool → Walk) (a : ℤ) : Finset Vertex :=
  (vertices w).filter (fun v => a ≤ level w v)

private def cutLower (w : Bool → Walk) (b : ℤ) : Finset Vertex :=
  (vertices w).filter (fun v => level w v ≤ b)

private def cutShell (w : Bool → Walk) (a b : ℤ) : Finset (Vertex × Vertex) :=
  (vertices w ×ˢ vertices w).filter (fun vw =>
    (vw.1.1 = vw.2.1 ∧ vw.1.2 < vw.2.2 ∧ level w vw.2 - level w vw.1 = a-1) ∨
    (vw.1.1 = false ∧ vw.2.1 = true ∧ level w vw.1 + level w vw.2 = b+1))

private def Walk.visits (w : Walk) (q : ℤ) : Finset ℕ :=
  (Icc 1 w.last).filter (fun i => w.height i = q)

private structure WalkFacts (w : Walk) : Prop where
  cross : ∀ {i j : ℕ} {q : ℤ}, i < j → j ≤ w.len →
    (w.height i < q ∧ q < w.height j ∨ w.height j < q ∧ q < w.height i) →
    ∃ t, i < t ∧ t < j ∧ w.height t = q
  visitsPos : ∀ {q : ℤ}, 0 < q → (w.visits q).Nonempty →
    ((w.visits q).card : ℤ) ≤ (w.up : ℤ) - q + 1
  visitsNeg : ∀ {q : ℤ}, q < 0 → (w.visits q).Nonempty →
    ((w.visits q).card : ℤ) ≤ (w.down : ℤ) + q + 1
  visitsZero : (w.visits 0).card ≤ min w.up w.down
  visitsAnyUp : ∀ q : ℤ, (w.visits q).card ≤ w.up + 1
  visitsAnyDown : ∀ q : ℤ, (w.visits q).card ≤ w.down + 1

private theorem mem_vertices {w : Bool → Walk} {v : Vertex} : v ∈ vertices w ↔ 1 ≤ v.2 ∧ v.2 ≤ (w v.1).last := by
  rcases v with ⟨b, i⟩
  cases b <;> simp [vertices] <;> omega


end HammingThree

private theorem finTwo_eq_of_two_ne {a b c : Fin 2} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem hammingShell_card {N : ℕ} (z : Fin N → Fin 2) (e : ℕ) :
    ((univ : Finset (Fin N → Fin 2)).filter fun x => hammingDist x z = e).card = N.choose e := by
  classical
  have hcard : ((univ : Finset (Fin N)).powersetCard e).card = N.choose e := by simp
  rw [← hcard]
  refine card_bij (fun x _ => univ.filter fun i => x i ≠ z i) ?_ ?_ ?_
  · intro x hx
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    funext i
    have hmem : x i ≠ z i ↔ y i ≠ z i := by
      simpa only [mem_filter, mem_univ, true_and] using
        (show i ∈ (univ.filter fun j => x j ≠ z j) ↔ i ∈ (univ.filter fun j => y j ≠ z j) by rw [hxy])
    by_cases h : x i = z i
    · exact h.trans (not_not.mp (fun hy => (hmem.mpr hy) h)).symm
    · exact finTwo_eq_of_two_ne h (hmem.mp h)
  · intro t ht
    let x : Fin N → Fin 2 := fun i => if i ∈ t then (if z i = 0 then 1 else 0) else z i
    have hx : univ.filter (fun i => x i ≠ z i) = t := by
      ext i
      simp only [mem_filter, mem_univ, true_and, x]
      by_cases hi : i ∈ t
      · by_cases hz : z i = 0 <;> simp [hi, hz, ne_comm]
      · simp [hi]
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, hx⟩
    simpa only [hammingDist, hx] using (mem_powersetCard.mp ht).2

private theorem hammingBall_card {N : ℕ} (z : Fin N → Fin 2) (r : ℕ) :
    ((univ : Finset (Fin N → Fin 2)).filter fun x => hammingDist x z ≤ r).card =
      ∑ e ∈ range (r + 1), N.choose e := by
  calc
    _ = ∑ e ∈ range (r+1), ((univ : Finset (Fin N → Fin 2)).filter fun x => hammingDist x z = e).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      ext x
      simp
    _ = _ := by simp_rw [hammingShell_card]


private theorem walk_down_cross {N : ℕ} {w : ℕ → ℤ}
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1)
    {a b : ℕ} {k : ℤ} (hab : a ≤ b) (hbN : b ≤ N)
    (ha : k < w a) (hb : w b ≤ k) :
    ∃ i, a ≤ i ∧ i < b ∧ w i = k + 1 ∧ w (i + 1) = k := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra! h
      have : a = b + 1 := by omega
      subst a
      omega
    by_cases h : w b ≤ k
    · obtain ⟨i, hai, hib, hi, hi'⟩ := ih hab' (by omega) h
      exact ⟨i, hai, by omega, hi, hi'⟩
    · have hs := hstep b (by omega)
      exact ⟨b, hab', by omega, by omega, by omega⟩

private theorem walk_strict_cross {N : ℕ} {w : ℕ → ℤ}
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1)
    {a b : ℕ} {k : ℤ} (hab : a ≤ b) (hbN : b ≤ N)
    (hk : w a < k ∧ k < w b ∨ w b < k ∧ k < w a) :
    ∃ t, a < t ∧ t < b ∧ w t = k := by
  rcases hk with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · have hnstep : ∀ i < N, (-w (i + 1)) = -w i + 1 ∨ (-w (i + 1)) = -w i - 1 := by
      intro i hi
      have hs := hstep i hi
      omega
    obtain ⟨i, hai, hib, _, hi⟩ :=
      walk_down_cross (w := fun t => -w t) (k := -k) hnstep hab hbN
        (by omega) (by omega)
    change -w (i + 1) = -k at hi
    refine ⟨i + 1, by omega, ?_, by omega⟩
    by_contra! h
    have he : i + 1 = b := by omega
    rw [he] at hi
    omega
  · obtain ⟨i, hai, hib, _, hi⟩ := walk_down_cross hstep hab hbN ha (by omega)
    refine ⟨i + 1, by omega, ?_, hi⟩
    by_contra! h
    have he : i + 1 = b := by omega
    rw [he] at hi
    omega


private def cutWord {N : ℕ} (t : ℕ) (i : Fin N) : Fin 2 :=
  if i.val < t then 0 else 1

private def reverseCutWord {N : ℕ} (t : ℕ) (i : Fin N) : Fin 2 :=
  if i.val < t then 1 else 0


private def mismatch (x z : Fin 2) : ℤ := if x ≠ z then 1 else 0

private theorem hammingDist_int_sum {N : ℕ} (x z : Fin N → Fin 2) :
    (hammingDist x z : ℤ) = ∑ i : Fin N, mismatch (x i) (z i) := by
  simp only [hammingDist, mismatch, Finset.sum_boole]

private theorem bit_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp


private def jumpPositions {N : ℕ} (x : Fin N → Fin 2) : Finset (Fin N) :=
  univ.filter (fun i : Fin N => ∃ j : Fin N, j.val = i.val + 1 ∧ x i ≠ x j)

private theorem mem_jumpPositions {N : ℕ} {x : Fin N → Fin 2} {i : Fin N} :
    i ∈ jumpPositions x ↔ ∃ j : Fin N, j.val = i.val + 1 ∧ x i ≠ x j := by
  simp [jumpPositions]

private theorem eq_of_no_jump_between {N : ℕ} {x : Fin N → Fin 2} {a b : Fin N}
    (hab : a.val ≤ b.val)
    (h : ∀ i : Fin N, a.val ≤ i.val → i.val < b.val → i ∉ jumpPositions x) :
    x b = x a := by
  have haux : ∀ n, a.val ≤ n → n ≤ b.val → ∀ hn : n < N, x ⟨n, hn⟩ = x a := by
    intro n han
    induction n, han using Nat.le_induction with
    | base => intros; rfl
    | succ n han ih =>
        intro hnb hn
        let i : Fin N := ⟨n, by omega⟩
        have he : x i = x ⟨n + 1, hn⟩ := by
          by_contra hne
          exact h i han (by show n < b.val; omega) (mem_jumpPositions.mpr ⟨_, rfl, hne⟩)
        exact he.symm.trans (ih (by omega) i.isLt)
  exact haux b.val hab le_rfl b.isLt

private theorem exists_cut_of_jumps_lt_two {N : ℕ} (hN : 0 < N) (x : Fin N → Fin 2)
    (hx : OMA.S_mo_491521.jumps x < 2) :
    ∃ t < N, x = cutWord t ∨ x = reverseCutWord t := by
  let first : Fin N := ⟨0, hN⟩
  change (jumpPositions x).card < 2 at hx
  by_cases hempty : (jumpPositions x).card = 0
  · have he := Finset.card_eq_zero.mp hempty
    have hall (i : Fin N) : x i = x first :=
      eq_of_no_jump_between (Nat.zero_le _) (fun j _ _ => by simp [he])
    refine ⟨0, hN, ?_⟩
    rcases bit_eq_zero_or_one (x first) with h | h
    · right
      funext i
      simp [reverseCutWord, hall i, h]
    · left
      funext i
      simp [cutWord, hall i, h]
  · have hcard : (jumpPositions x).card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hjmem : j ∈ jumpPositions x := by simp [hj]
    obtain ⟨k, hk, hne⟩ := mem_jumpPositions.mp hjmem
    have hleft (i : Fin N) (hi : i.val < k.val) : x i = x first := by
      apply eq_of_no_jump_between (Nat.zero_le _)
      intro p _ hp
      rw [hj, Finset.mem_singleton]
      intro h
      have hv := congrArg Fin.val h
      omega
    have hjfirst : x j = x first := hleft j (by omega)
    have hright (i : Fin N) (hi : k.val ≤ i.val) : x i = x k := by
      apply eq_of_no_jump_between hi
      intro p hp _
      rw [hj, Finset.mem_singleton]
      intro h
      have hv := congrArg Fin.val h
      omega
    refine ⟨k.val, k.isLt, ?_⟩
    rcases bit_eq_zero_or_one (x first) with hfirst | hfirst
    · have hk' : x k = 1 := by
        rcases bit_eq_zero_or_one (x k) with h | h
        · exact False.elim (hne (by rw [hjfirst, hfirst, h]))
        · exact h
      left
      funext i
      by_cases hi : i.val < k.val
      · simp [cutWord, hi, hleft i hi, hfirst]
      · simp [cutWord, hi, hright i (Nat.le_of_not_gt hi), hk']
    · have hk' : x k = 0 := by
        rcases bit_eq_zero_or_one (x k) with h | h
        · exact h
        · exact False.elim (hne (by rw [hjfirst, hfirst, h]))
      right
      funext i
      by_cases hi : i.val < k.val
      · simp [reverseCutWord, hi, hleft i hi, hfirst]
      · simp [reverseCutWord, hi, hright i (Nat.le_of_not_gt hi), hk']



open Finset

namespace HammingThree

private def signedPrefix {N : ℕ} (z : Fin N → Fin 2) (t : ℕ) : ℤ :=
  ∑ i : Fin N, if i.val < t then if z i = 1 then 1 else -1 else 0

private def ones {N : ℕ} (z : Fin N → Fin 2) : ℕ :=
  ((univ : Finset (Fin N)).filter (fun i => z i = 1)).card
private def constantCount (N r h : ℕ) : ℕ :=
  if h ≤ r ∨ N ≤ h + r then 1 else 0


private def lowPairs (N r h : ℕ) (w : ℕ → ℤ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter (fun ab => ab.1 < ab.2 ∧
    ((h : ℤ) - r ≤ w ab.2 - w ab.1 ∨
    w ab.2 - w ab.1 ≤ (h : ℤ) + r - N))

private def shellTriples (N r h : ℕ) (w : ℕ → ℤ) : Finset (ℕ × ℕ × ℕ) :=
  ((range N) ×ˢ ((range N) ×ˢ (range N))).filter (fun abc =>
    0 < abc.1 ∧ abc.1 < abc.2.1 ∧ abc.2.1 < abc.2.2 ∧
      w abc.1 + w abc.2.2 - w abc.2.1 = (h : ℤ) - r - 1)

end HammingThree

namespace HammingThree

private def Walk.before (w : Walk) (dir : Bool) (n : ℕ) : ℕ :=
  ((range n).filter (fun i => w.height (i+1) = w.height i + if dir then 1 else -1)).card

private theorem Walk.before_mono (w : Walk) (dir : Bool) {i j : ℕ} (h : i ≤ j) :
    w.before dir i ≤ w.before dir j :=
  card_le_card (filter_subset_filter _ (range_mono h))

private theorem Walk.before_succ (w : Walk) (dir : Bool) (i : ℕ) :
    w.before dir (i+1) = w.before dir i +
      if w.height (i+1) = w.height i + (if dir then 1 else -1) then 1 else 0 := by
  unfold Walk.before
  rw [range_add_one, filter_insert]
  by_cases h : w.height (i+1) = w.height i + (if dir then 1 else -1)
  · simp [h, card_insert_of_notMem]
  · simp [h]

private theorem Walk.prefix_counts (w : Walk) {i : ℕ} (hi : i ≤ w.len) :
    w.before true i + w.before false i = i ∧
    w.height i = (w.before true i : ℤ) - w.before false i := by
  induction i with
  | zero => simp [Walk.before, w.start]
  | succ i ih =>
    obtain ⟨hcard, hheight⟩ := ih (by omega)
    rw [w.before_succ true i, w.before_succ false i]
    simp only [if_true, Bool.false_eq_true, if_false]
    rcases w.step i (by omega) with hs | hs
    · have hn : w.height (i+1) ≠ w.height i + -1 := by omega
      rw [if_pos hs, if_neg hn]
      omega
    · have hn : w.height (i+1) ≠ w.height i + 1 := by omega
      have hs' : w.height (i+1) = w.height i + -1 := by omega
      rw [if_neg hn, if_pos hs']
      omega

private theorem Walk.before_up (w : Walk) : w.before true w.len = w.up := rfl

private theorem Walk.before_down (w : Walk) : w.before false w.len = w.down := by
  simp [Walk.before, Walk.down, sub_eq_add_neg]

private theorem Walk.rise_le_up (w : Walk) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.len) :
    w.height j - w.height i ≤ (w.before true j : ℤ) - w.before true i := by
  have hi := w.prefix_counts (hij.trans hj)
  have hj' := w.prefix_counts hj
  have hm := w.before_mono false hij
  omega

private theorem Walk.visit_injective (w : Walk) (dir : Bool) (q : ℤ) :
    Set.InjOn (w.before dir) (w.visits q : Set ℕ) := by
  intro i hi j hj hij
  have hi' := mem_filter.mp (show i ∈ w.visits q from hi)
  have hj' := mem_filter.mp (show j ∈ w.visits q from hj)
  have hn := w.prefix_counts ((mem_Icc.mp hi'.1).2.trans w.last_le)
  have hm := w.prefix_counts ((mem_Icc.mp hj'.1).2.trans w.last_le)
  cases dir <;> omega

private theorem Walk.visits_le_interval (w : Walk) (dir : Bool) (q L : ℤ)
    (hL : ∀ i ∈ w.visits q, L ≤ (w.before dir i : ℤ)) :
    (w.visits q).card ≤ ((w.before dir w.len : ℤ) + 1 - L).toNat := by
  have hc := card_le_card_of_injOn (fun i => (w.before dir i : ℤ))
    (s := w.visits q) (t := Icc L (w.before dir w.len : ℤ))
    (by
      intro i hi
      have hi' := mem_filter.mp (show i ∈ w.visits q from hi)
      have hm := w.before_mono dir ((mem_Icc.mp hi'.1).2.trans w.last_le)
      change (w.before dir i : ℤ) ∈ Icc L (w.before dir w.len : ℤ)
      exact mem_Icc.mpr ⟨hL i hi, by exact_mod_cast hm⟩)
    (by
      intro i hi j hj hij
      change (w.before dir i : ℤ) = w.before dir j at hij
      exact w.visit_injective dir q hi hj (by exact_mod_cast hij))
  simpa [Int.card_Icc] using hc

private theorem Walk.facts (w : Walk) : WalkFacts w := by
  constructor
  · intro i j q hij hj hcross
    exact walk_strict_cross (fun i hi => w.step i hi) (Nat.le_of_lt hij) hj hcross
  · intro q hq hne
    have hb := w.visits_le_interval true q q (fun i hi => by
      have h := mem_filter.mp (show i ∈ w.visits q from hi)
      have hs := w.prefix_counts ((mem_Icc.mp h.1).2.trans w.last_le)
      omega)
    rw [w.before_up] at hb
    have hn := card_pos.mpr hne
    omega
  · intro q hq hne
    have hb := w.visits_le_interval false q (-q) (fun i hi => by
      have h := mem_filter.mp (show i ∈ w.visits q from hi)
      have hs := w.prefix_counts ((mem_Icc.mp h.1).2.trans w.last_le)
      omega)
    rw [w.before_down] at hb
    have hn := card_pos.mpr hne
    omega
  · apply le_min
    · have hb := w.visits_le_interval true 0 1 (fun i hi => by
        have h := mem_filter.mp (show i ∈ w.visits 0 from hi)
        have hs := w.prefix_counts ((mem_Icc.mp h.1).2.trans w.last_le)
        have hi' := (mem_Icc.mp h.1).1
        omega)
      rw [w.before_up] at hb
      omega
    · have hb := w.visits_le_interval false 0 1 (fun i hi => by
        have h := mem_filter.mp (show i ∈ w.visits 0 from hi)
        have hs := w.prefix_counts ((mem_Icc.mp h.1).2.trans w.last_le)
        have hi' := (mem_Icc.mp h.1).1
        omega)
      rw [w.before_down] at hb
      omega
  · intro q
    have hb := w.visits_le_interval true q 0 (by intros; omega)
    rw [w.before_up] at hb
    omega
  · intro q
    have hb := w.visits_le_interval false q 0 (by intros; omega)
    rw [w.before_down] at hb
    omega

end HammingThree

namespace HammingThree

private def rightWalk (w : ℕ → ℤ) (N t : ℕ)
    (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1) : Walk where
  height j := w N - w (N-j)
  len := N-t
  last := N-t-1
  start := by simp
  step j hj := by
    have hi : N-(j+1) < N := by omega
    have he : N-(j+1)+1 = N-j := by omega
    have hs := hstep _ hi
    rw [he] at hs
    rcases hs with hs | hs
    · left; omega
    · right; omega
  last_le := by omega
  len_le := by omega

private def leftWalk (w : ℕ → ℤ) (t o : ℕ) (hzero : w 0 = 0)
    (hstep : ∀ i < t, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1)
    (ho : o ≤ 1) (ht : 2*o ≤ t) : Walk where
  height j := -w j
  len := t-2*o
  last := t-1-o
  start := by simp [hzero]
  step j hj := by
    rcases hstep j (by omega) with hs | hs
    · right; omega
    · left; omega
  last_le := by omega
  len_le := by omega

private def cutWalks (w : ℕ → ℤ) (N t o : ℕ) (ht : t < N) (hzero : w 0 = 0)
    (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1)
    (ho : o ≤ 1) (hot : 2*o ≤ t) : Bool → Walk
  | false => leftWalk w t o hzero (fun i hi => hstep i (hi.trans ht)) ho hot
  | true => rightWalk w N t hstep

private theorem cutWalks_balance {w : ℕ → ℤ} {N t o h : ℕ} (ht : t < N)
    (hzero : w 0 = 0) (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1)
    (ho : o ≤ 1) (hot : 2*o ≤ t) (hend : w N = 2*(h : ℤ)-N)
    (hreturn : w (t-2*o) = w t) :
    let W := cutWalks w N t o ht hzero hstep ho hot
    ((W false).up + (W true).up : ℤ) = (h : ℤ) - w t - o ∧
    ((W false).down + (W true).down : ℤ) = (N : ℤ) - h + w t - o := by
  dsimp only
  let W := cutWalks w N t o ht hzero hstep ho hot
  have hf := (W false).prefix_counts (Nat.le_refl (W false).len)
  have hg := (W true).prefix_counts (Nat.le_refl (W true).len)
  rw [Walk.before_up, Walk.before_down] at hf hg
  change (W false).up + (W false).down = t-2*o ∧
    -w (t-2*o) = ((W false).up : ℤ) - (W false).down at hf
  change (W true).up + (W true).down = N-t ∧
    w N-w (N-(N-t)) = ((W true).up : ℤ) - (W true).down at hg
  have ht' : N-(N-t) = t := by omega
  rw [ht', hend] at hg
  rw [hreturn] at hf
  change ((W false).up + (W true).up : ℤ) = _ ∧
    ((W false).down + (W true).down : ℤ) = _
  omega

private def cutAllowed (t o s : ℕ) : Prop := o = 0 ∨ s ≠ t-1

private instance (t o s : ℕ) : Decidable (cutAllowed t o s) := by
  unfold cutAllowed
  infer_instance

private def cutIndex (N : ℕ) (v : Vertex) : ℕ := if v.1 then N-v.2 else v.2

private theorem cutIndex_bounds {w : ℕ → ℤ} {N t o : ℕ} (ht : t < N)
    (hzero : w 0 = 0) (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1)
    (ho : o ≤ 1) (hot : 2*o ≤ t) (v : Vertex)
    (hv : v ∈ vertices (cutWalks w N t o ht hzero hstep ho hot)) :
    0 < cutIndex N v ∧ cutIndex N v < N ∧ cutIndex N v ≠ t ∧
      cutAllowed t o (cutIndex N v) := by
  obtain ⟨b, j⟩ := v
  have hj := mem_vertices.mp hv
  cases b
  · change 1 ≤ j ∧ j ≤ t-1-o at hj
    simp only [cutIndex, cutAllowed, Bool.false_eq_true, if_false]
    omega
  · change 1 ≤ j ∧ j ≤ N-t-1 at hj
    simp only [cutIndex, cutAllowed, if_true]
    omega

private def cutVertex (N t s : ℕ) : Vertex :=
  if s < t then (false,s) else (true,N-s)

private theorem mem_cutVertex {w : ℕ → ℤ} {N t o s : ℕ} (ht : t < N)
    (hzero : w 0 = 0) (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1)
    (ho : o ≤ 1) (hot : 2*o ≤ t) (hs : 0 < s) (hsN : s < N) (hst : s ≠ t)
    (ha : cutAllowed t o s) :
    cutVertex N t s ∈ vertices (cutWalks w N t o ht hzero hstep ho hot) := by
  apply mem_vertices.mpr
  unfold cutVertex
  rcases ha with ha | ha <;> split <;> rename_i h
  all_goals first | change 1 ≤ s ∧ s ≤ t-1-o | change 1 ≤ N-s ∧ N-s ≤ N-t-1
  all_goals omega

private theorem cutIndex_vertex {N t s : ℕ} (hs : s ≤ N) :
    cutIndex N (cutVertex N t s) = s := by
  unfold cutVertex
  split <;> simp [cutIndex]
  omega

end HammingThree

namespace HammingThree

private def lowAt (N r h : ℕ) (w : ℕ → ℤ) (t o : ℕ) : Finset (ℕ × ℕ) :=
  (lowPairs N r h w).filter fun p =>
    (p.1 = t ∨ p.2 = t) ∧ cutAllowed t o p.1 ∧ cutAllowed t o p.2

private def shellAt (N r h : ℕ) (w : ℕ → ℤ) (t o : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (shellTriples N r h w).filter fun p =>
    (p.1 = t ∨ p.2.1 = t ∨ p.2.2 = t) ∧
      cutAllowed t o p.1 ∧ cutAllowed t o p.2.1 ∧ cutAllowed t o p.2.2

private def cutLowVertices (W : Bool → Walk) (a b : ℤ) : Finset Vertex :=
  cutUpper W a ∪ cutLower W b ∪ (if a ≤ 0 ∨ 0 ≤ b then {(false,0)} else ∅)

private theorem cutLowVertices_card (W : Bool → Walk) (a b : ℤ) :
    (cutLowVertices W a b).card ≤ (cutUpper W a).card + (cutLower W b).card +
      (if a ≤ 0 ∨ 0 ≤ b then 1 else 0) := by
  unfold cutLowVertices
  refine (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) ?_)
  split <;> simp_all

private def lowCutMap (N t : ℕ) (p : ℕ × ℕ) : Vertex :=
  let s := if p.1 = t then p.2 else p.1
  cutVertex N t s

private theorem lowAt_card_le {w : ℕ → ℤ} {N r h t o : ℕ} (ht0 : 0 < t) (ht : t < N)
    (hzero : w 0 = 0) (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1)
    (ho : o ≤ 1) (hot : 2*o ≤ t) (hend : w N = 2*(h : ℤ)-N) :
    let W := cutWalks w N t o ht hzero hstep ho hot
    let a := (h : ℤ) - r - w t
    let b := (h : ℤ) + r - N - w t
    (lowAt N r h w t o).card ≤ (cutLowVertices W a b).card := by
  dsimp only
  let W := cutWalks w N t o ht hzero hstep ho hot
  let a := (h : ℤ) - r - w t
  let b := (h : ℤ) + r - N - w t
  change (lowAt N r h w t o).card ≤ (cutLowVertices W a b).card
  apply card_le_card_of_injOn (lowCutMap N t)
  · rintro ⟨x,y⟩ hp
    have hp' : (x,y) ∈ lowAt N r h w t o := hp
    simp only [lowAt, lowPairs, mem_filter, mem_product, mem_range] at hp'
    rcases hp' with ⟨⟨⟨hxN,hyN⟩,hxy,hlow⟩,hcut,hx,hy⟩
    rcases hcut with rfl | rfl
    · have hty : ¬ y < x := by omega
      have hypos : 0 < y := by omega
      have hyx : y ≠ x := by omega
      have hv := mem_cutVertex ht hzero hstep ho hot hypos hyN hyx hy
      change cutVertex N x y ∈ vertices W at hv
      change lowCutMap N x (x,y) ∈ cutLowVertices W a b
      simp only [lowCutMap, if_true, cutLowVertices, mem_union, cutUpper, cutLower, mem_filter, hv, true_and]
      have hlevel : level W (cutVertex N x y) = w N - w y := by
        have he : N-(N-y) = y := by omega
        simp [cutVertex, hty, level, W, cutWalks, rightWalk, he]
      rw [hlevel, hend]
      dsimp [a,b]
      rcases hlow with hh | hh <;> omega
    · have hxy' : x ≠ y := by omega
      by_cases hx0 : x = 0
      · subst x
        change lowCutMap N y (0,y) ∈ cutLowVertices W a b
        apply mem_union.mpr
        right
        have hroot : a ≤ 0 ∨ 0 ≤ b := by
          dsimp [a,b]
          rw [hzero] at hlow
          rcases hlow with hh | hh <;> omega
        simp [lowCutMap, cutVertex, hxy', hxy, hroot]
      · have hv := mem_cutVertex ht hzero hstep ho hot (Nat.pos_of_ne_zero hx0) hxN hxy' hx
        change cutVertex N y x ∈ vertices W at hv
        change lowCutMap N y (x,y) ∈ cutLowVertices W a b
        simp only [lowCutMap, if_neg hxy', cutLowVertices, mem_union, cutUpper, cutLower, mem_filter, hv, true_and]
        have hlevel : level W (cutVertex N y x) = -w x := by
          simp [cutVertex, hxy, level, W, cutWalks, leftWalk]
        rw [hlevel]
        dsimp [a,b]
        rcases hlow with hh | hh <;> omega
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hy he
    have hx' : (x,y) ∈ lowAt N r h w t o := hx
    have hy' : (u,v) ∈ lowAt N r h w t o := hy
    simp only [lowAt, lowPairs, mem_filter, mem_product, mem_range] at hx' hy'
    rcases hx' with ⟨⟨⟨hxN,hyN⟩,hxy,_⟩,hxcut,_,_⟩
    rcases hy' with ⟨⟨⟨huN,hvN⟩,huv,_⟩,hycut,_,_⟩
    have he' := congrArg (cutIndex N) he
    change cutIndex N (cutVertex N t (if x=t then y else x)) =
      cutIndex N (cutVertex N t (if u=t then v else u)) at he'
    rw [cutIndex_vertex (by split <;> omega), cutIndex_vertex (by split <;> omega)] at he'
    apply Prod.ext <;> rcases hxcut with hxcut | hxcut <;> rcases hycut with hycut | hycut <;>
      (repeat' split at he') <;> omega

private def shellCutMap (N t : ℕ) (p : Vertex × Vertex) : ℕ × ℕ × ℕ :=
  match p.1.1, p.2.1 with
  | false, false => (p.1.2,p.2.2,t)
  | true, true => (t,N-p.2.2,N-p.1.2)
  | _, _ => (p.1.2,t,N-p.2.2)

private theorem shellAt_card_ge {w : ℕ → ℤ} {N r h t o : ℕ} (ht0 : 0 < t) (ht : t < N)
    (hzero : w 0 = 0) (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1)
    (ho : o ≤ 1) (hot : 2*o ≤ t) (hend : w N = 2*(h : ℤ)-N) :
    let W := cutWalks w N t o ht hzero hstep ho hot
    let a := (h : ℤ) - r - w t
    let b := (h : ℤ) + r - N - w t
    (cutShell W a b).card ≤ (shellAt N r h w t o).card := by
  dsimp only
  let W := cutWalks w N t o ht hzero hstep ho hot
  let a := (h : ℤ) - r - w t
  let b := (h : ℤ) + r - N - w t
  change (cutShell W a b).card ≤ (shellAt N r h w t o).card
  apply card_le_card_of_injOn (shellCutMap N t)
  · rintro ⟨⟨d,i⟩,⟨e,j⟩⟩ hp
    have hp' : ((d,i),(e,j)) ∈ cutShell W a b := hp
    simp only [cutShell, mem_filter, mem_product] at hp'
    obtain ⟨⟨hi,hj⟩,hcase⟩ := hp'
    have hui := cutIndex_bounds ht hzero hstep ho hot (d,i) hi
    have huj := cutIndex_bounds ht hzero hstep ho hot (e,j) hj
    have hvi := mem_vertices.mp hi
    have hvj := mem_vertices.mp hj
    have hat : cutAllowed t o t := by unfold cutAllowed; omega
    change shellCutMap N t ((d,i),(e,j)) ∈ shellAt N r h w t o
    cases d <;> cases e
    all_goals simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false,
      false_or, true_and] at hcase
    · change 1 ≤ i ∧ i ≤ t-1-o at hvi
      change 1 ≤ j ∧ j ≤ t-1-o at hvj
      simp only [cutIndex, Bool.false_eq_true, if_false] at hui huj
      change i < j ∧ -w j - -w i = a-1 at hcase
      simp only [shellCutMap, shellAt, shellTriples, mem_filter, mem_product, mem_range, hat,
        hui.2.2.2, huj.2.2.2, or_true, and_true]
      dsimp [a] at hcase
      omega
    · change 1 ≤ i ∧ i ≤ t-1-o at hvi
      change 1 ≤ j ∧ j ≤ N-t-1 at hvj
      simp only [cutIndex, Bool.false_eq_true, if_false, if_true] at hui huj
      change -w i + (w N - w (N-j)) = b+1 at hcase
      simp only [shellCutMap, shellAt, shellTriples, mem_filter, mem_product, mem_range, hat,
        hui.2.2.2, huj.2.2.2, or_true, true_or, and_true]
      dsimp [b] at hcase
      omega
    · change 1 ≤ i ∧ i ≤ N-t-1 at hvi
      change 1 ≤ j ∧ j ≤ N-t-1 at hvj
      simp only [cutIndex, if_true] at hui huj
      change i < j ∧ (w N - w (N-j)) - (w N - w (N-i)) = a-1 at hcase
      simp only [shellCutMap, shellAt, shellTriples, mem_filter, mem_product, mem_range, hat,
        hui.2.2.2, huj.2.2.2, true_or, and_true]
      dsimp [a] at hcase
      omega
  · rintro ⟨⟨d,i⟩,⟨e,j⟩⟩ hp ⟨⟨f,k⟩,⟨g,l⟩⟩ hq he
    have hp' : ((d,i),(e,j)) ∈ cutShell W a b := hp
    have hq' : ((f,k),(g,l)) ∈ cutShell W a b := hq
    simp only [cutShell, mem_filter, mem_product] at hp' hq'
    obtain ⟨⟨hi,hj⟩,hcase⟩ := hp'
    obtain ⟨⟨hk,hl⟩,hcase'⟩ := hq'
    have hvi := mem_vertices.mp hi
    have hvj := mem_vertices.mp hj
    have hvk := mem_vertices.mp hk
    have hvl := mem_vertices.mp hl
    cases d <;> cases e <;> cases f <;> cases g
    all_goals simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_false,
      false_or, true_and] at hcase hcase'
    all_goals first | change 1 ≤ i ∧ i ≤ t-1-o at hvi | change 1 ≤ i ∧ i ≤ N-t-1 at hvi
    all_goals first | change 1 ≤ j ∧ j ≤ t-1-o at hvj | change 1 ≤ j ∧ j ≤ N-t-1 at hvj
    all_goals first | change 1 ≤ k ∧ k ≤ t-1-o at hvk | change 1 ≤ k ∧ k ≤ N-t-1 at hvk
    all_goals first | change 1 ≤ l ∧ l ≤ t-1-o at hvl | change 1 ≤ l ∧ l ≤ N-t-1 at hvl
    all_goals simp only [shellCutMap, Prod.mk.injEq] at he
    all_goals first | (exfalso; omega) | (simp; omega)

end HammingThree

namespace HammingThree

open Finset

private noncomputable def cutFirst (w : Walk) (q : ℤ) : ℕ := by
  classical
  exact if h : ∃ i, 1 ≤ i ∧ i ≤ w.last ∧ w.height i = q then Nat.find h else 0

private theorem cutFirst_spec {w : Walk} {q : ℤ}
    (h : ∃ i, 1 ≤ i ∧ i ≤ w.last ∧ w.height i = q) :
    1 ≤ cutFirst w q ∧ cutFirst w q ≤ w.last ∧ w.height (cutFirst w q) = q := by
  classical
  simpa [cutFirst, h] using Nat.find_spec h

private theorem cutFirst_le {w : Walk} {q : ℤ} {i : ℕ}
    (hi : 1 ≤ i ∧ i ≤ w.last ∧ w.height i = q) : cutFirst w q ≤ i := by
  classical
  have h : ∃ t, 1 ≤ t ∧ t ≤ w.last ∧ w.height t = q := ⟨i, hi⟩
  simpa [cutFirst, h] using Nat.find_min' h hi

private noncomputable def cutLater (w : Walk) (i : ℕ) (q : ℤ) : ℕ := by
  classical
  exact if h : ∃ t, i < t ∧ t ≤ w.last ∧ w.height t = q then Nat.find h else 0

private theorem cutLater_spec {w : Walk} {i : ℕ} {q : ℤ}
    (h : ∃ t, i < t ∧ t ≤ w.last ∧ w.height t = q) :
    i < cutLater w i q ∧ cutLater w i q ≤ w.last ∧ w.height (cutLater w i q) = q := by
  classical
  simpa [cutLater, h] using Nat.find_spec h

private lemma cutBound_positive (w : Bool → Walk) (Q r : ℕ) (a b : ℤ)
    (hb : b = (r : ℤ) - Q) (hgap : 4 ≤ a - b)
    (hQ : Q = (w false).down + (w true).down)
    (he : (w false).lastHeight + (w true).lastHeight = a + b)
    (hw : ∀ j, WalkFacts (w j)) (ha : 2 ≤ a) :
    (cutUpper w a).card + (cutLower w b).card ≤
      (cutShell w a b).card + (if a ≤ 0 ∨ 0 ≤ b then r else r + 1) := by
  classical
  let s (j : Bool) := (w j).lastHeight - a + 1
  have hs : s false + s true = 2 - (a - b) := by dsimp [s]; omega
  have hlast (j : Bool) : (w j).lastHeight = s j + a - 1 := by dsimp [s]; omega
  have hother (j : Bool) : (w (!j)).lastHeight = b + 1 - s j := by
    cases j <;> simp only [Bool.not_false, Bool.not_true] <;> rw [hlast] <;> omega
  let U := cutUpper w a
  let L := cutLower w b
  let S := L.filter fun v => level w v < s v.1
  let C (j : Bool) := L.filter fun v => v.1 = j ∧ s j < level w v
  let E (j : Bool) := L.filter fun v => v.1 = j ∧ level w v = s j
  let fu (v : Vertex) : Vertex × Vertex :=
    ((v.1, cutFirst (w v.1) (level w v - a + 1)), v)
  let fs (v : Vertex) : Vertex × Vertex :=
    (v, (v.1, cutLater (w v.1) v.2 (level w v + a - 1)))
  let fc (j : Bool) (v : Vertex) : Vertex × Vertex :=
    let t : Vertex := (!j, cutFirst (w (!j)) (b + 1 - level w v))
    if j then (t, v) else (v, t)
  have hU {v : Vertex} (hv : v ∈ U) : v ∈ vertices w ∧ a ≤ level w v :=
    mem_filter.mp hv
  have hL {v : Vertex} (hv : v ∈ L) : v ∈ vertices w ∧ level w v ≤ b :=
    mem_filter.mp hv
  have hS {v : Vertex} (hv : v ∈ S) : v ∈ L ∧ level w v < s v.1 :=
    mem_filter.mp hv
  have hC {j : Bool} {v : Vertex} (hv : v ∈ C j) :
      v ∈ L ∧ v.1 = j ∧ s j < level w v := mem_filter.mp hv
  have hE {j : Bool} {v : Vertex} (hv : v ∈ E j) :
      v ∈ L ∧ v.1 = j ∧ level w v = s j := mem_filter.mp hv
  have hUdata {v : Vertex} (hv : v ∈ U) :
      fu v ∈ cutShell w a b ∧
      (fu v).1.2 = cutFirst (w (fu v).1.1) (level w (fu v).1) ∧
      0 < level w (fu v).1 := by
    obtain ⟨hv, hq⟩ := hU hv
    obtain ⟨hi, hil⟩ := mem_vertices.mp hv
    let q := level w v - a + 1
    have hpos : 0 < q := by dsimp [q]; omega
    have hlt : q < (w v.1).height v.2 := by dsimp [q, level]; omega
    obtain ⟨t, ht0, hti, htq⟩ := (hw v.1).cross (by omega : 0 < v.2)
      (hil.trans (w v.1).last_le) (Or.inl ⟨by rw [(w v.1).start]; exact hpos, hlt⟩)
    have ht : 1 ≤ t ∧ t ≤ (w v.1).last ∧ (w v.1).height t = q :=
      ⟨by omega, by omega, htq⟩
    obtain ⟨hmin, hmax, hlevel⟩ := cutFirst_spec ⟨t, ht⟩
    have hfirst : cutFirst (w v.1) q < v.2 := lt_of_le_of_lt (cutFirst_le ht) hti
    have hmember : (v.1, cutFirst (w v.1) q) ∈ vertices w := mem_vertices.mpr ⟨hmin, hmax⟩
    change (((v.1, cutFirst (w v.1) q), v) ∈ cutShell w a b) ∧
      cutFirst (w v.1) q = cutFirst (w v.1) ((w v.1).height (cutFirst (w v.1) q)) ∧
      0 < (w v.1).height (cutFirst (w v.1) q)
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hmember, hv⟩, Or.inl ⟨rfl, hfirst, ?_⟩⟩,
      by rw [hlevel], by rw [hlevel]; exact hpos⟩
    change level w v - (w v.1).height (cutFirst (w v.1) q) = a - 1
    rw [hlevel]
    dsimp [q]
    omega
  have hSdata {v : Vertex} (hv : v ∈ S) : fs v ∈ cutShell w a b := by
    obtain ⟨hv, hq⟩ := hS hv
    obtain ⟨hv, _⟩ := hL hv
    obtain ⟨hi, hil⟩ := mem_vertices.mp hv
    let q := level w v + a - 1
    have hbase : (w v.1).height v.2 < q := by dsimp [q, level]; omega
    have htop : q < (w v.1).height (w v.1).len := by
      change q < (w v.1).lastHeight
      rw [hlast]
      dsimp [q]
      omega
    have hilen : v.2 < (w v.1).len := by
      have hle := hil.trans (w v.1).last_le
      by_contra! hn
      have hiEq : v.2 = (w v.1).len := by omega
      rw [hiEq] at hbase
      omega
    obtain ⟨t, ht, htlen, htq⟩ := (hw v.1).cross hilen le_rfl (Or.inl ⟨hbase, htop⟩)
    obtain ⟨hlt, hmax, hlevel⟩ := cutLater_spec ⟨t, ht,
      by have := (w v.1).len_le; omega, htq⟩
    have hmember : (v.1, cutLater (w v.1) v.2 q) ∈ vertices w :=
      mem_vertices.mpr ⟨by omega, hmax⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hv, hmember⟩, Or.inl ⟨rfl, hlt, ?_⟩⟩
    change (w v.1).height (cutLater (w v.1) v.2 q) - level w v = a - 1
    rw [hlevel]
    dsimp [q]
    omega
  let onWalk (j : Bool) (p : Vertex × Vertex) : Vertex := if j then p.2 else p.1
  have hCdata {j : Bool} {v : Vertex} (hv : v ∈ C j) :
      fc j v ∈ cutShell w a b ∧ (fc j v).1.1 = false ∧ (fc j v).2.1 = true ∧
      onWalk j (fc j v) = v ∧
      (onWalk (!j) (fc j v)).2 = cutFirst (w (!j)) (level w (onWalk (!j) (fc j v))) ∧
      0 < level w (onWalk (!j) (fc j v)) := by
    obtain ⟨hvl, hj, hq⟩ := hC hv
    obtain ⟨hvv, hbq⟩ := hL hvl
    let q := b + 1 - level w v
    have hpos : 0 < q := by dsimp [q]; omega
    have htop : q < (w (!j)).height (w (!j)).len := by
      change q < (w (!j)).lastHeight
      rw [hother]
      dsimp [q]
      omega
    have hlen : 0 < (w (!j)).len := by
      by_contra! hn
      have hzero : (w (!j)).len = 0 := by omega
      rw [hzero, (w (!j)).start] at htop
      omega
    obtain ⟨t, ht, htlen, htq⟩ := (hw (!j)).cross hlen le_rfl
      (Or.inl ⟨by rw [(w (!j)).start]; exact hpos, htop⟩)
    have ht' : 1 ≤ t ∧ t ≤ (w (!j)).last ∧ (w (!j)).height t = q :=
      ⟨by omega, by have := (w (!j)).len_le; omega, htq⟩
    obtain ⟨hmin, hmax, hlevel⟩ := cutFirst_spec ⟨t, ht'⟩
    let z : Vertex := (!j, cutFirst (w (!j)) q)
    have hz : z ∈ vertices w := mem_vertices.mpr ⟨hmin, hmax⟩
    have hzj : z.1 = !j := rfl
    have hzq : level w z = q := hlevel
    have hzfirst : z.2 = cutFirst (w (!j)) (level w z) := by rw [hzq]
    have hzpos : 0 < level w z := hzq.symm ▸ hpos
    have hsum : level w v + level w z = b + 1 := by rw [hzq]; dsimp [q]; omega
    cases j
    · change (v, z) ∈ cutShell w a b ∧ v.1 = false ∧ z.1 = true ∧
        v = v ∧ z.2 = cutFirst (w true) (level w z) ∧ 0 < level w z
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvv, hz⟩, Or.inr ⟨hj, hzj, hsum⟩⟩,
        hj, hzj, rfl, hzfirst, hzpos⟩
    · change (z, v) ∈ cutShell w a b ∧ z.1 = false ∧ v.1 = true ∧
        v = v ∧ z.2 = cutFirst (w false) (level w z) ∧ 0 < level w z
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz, hvv⟩, Or.inr ⟨hzj, hj, by simpa only [add_comm] using hsum⟩⟩,
        hzj, hj, rfl, hzfirst, hzpos⟩
  let UI := U.image fu
  let SI := S.image fs
  let CI (j : Bool) := (C j).image (fc j)
  let A := UI ∩ SI
  let B := CI false ∩ CI true
  have hUI : UI.card = U.card := card_image_of_injOn fun _ _ _ _ hh => congrArg Prod.snd hh
  have hSI : SI.card = S.card := card_image_of_injOn fun _ _ _ _ hh => congrArg Prod.fst hh
  have hCI (j : Bool) : (CI j).card = (C j).card := by
    apply card_image_of_injOn
    intro v hv z hz hvz
    exact (hCdata hv).2.2.2.1.symm.trans
      ((congrArg (onWalk j) hvz).trans (hCdata hz).2.2.2.1)
  have hSameCross : Disjoint (UI ∪ SI) (CI false ∪ CI true) := by
    rw [disjoint_left]
    intro p hp hc
    have hsame : p.1.1 = p.2.1 := by
      rcases mem_union.mp hp with hp | hp <;> obtain ⟨v, _, rfl⟩ := mem_image.mp hp <;> rfl
    have hcross (j : Bool) (hj : p ∈ CI j) : p.1.1 = false ∧ p.2.1 = true := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
      exact ⟨(hCdata hv).2.1, (hCdata hv).2.2.1⟩
    obtain ⟨h0, h1⟩ := (mem_union.mp hc).elim (hcross false) (hcross true)
    simp [h0, h1] at hsame
  have htotal : U.card + S.card + (C false).card + (C true).card ≤
      (cutShell w a b).card + A.card + B.card := by
    have hsub : (UI ∪ SI) ∪ (CI false ∪ CI true) ⊆ cutShell w a b := by
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · rcases mem_union.mp hp with hp | hp
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
          exact (hUdata hv).1
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
          exact hSdata hv
      · have hsubC (j : Bool) (hj : p ∈ CI j) : p ∈ cutShell w a b := by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
          exact (hCdata hv).1
        exact (mem_union.mp hp).elim (hsubC false) (hsubC true)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hSameCross] at hc
    have h1 := card_union_add_card_inter UI SI
    have h2 := card_union_add_card_inter (CI false) (CI true)
    change _ + A.card = _ at h1
    change _ + B.card = _ at h2
    rw [hUI, hSI] at h1
    rw [hCI, hCI] at h2
    omega
  have hPartition : L.card ≤ S.card + (C false).card + (C true).card +
      (E false).card + (E true).card := by
    have hsub : L ⊆ S ∪ (C false ∪ C true) ∪ (E false ∪ E true) := by
      intro v hv
      rcases lt_trichotomy (level w v) (s v.1) with hlt | heq | hgt
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv, hlt⟩))
      · have hmem : v ∈ E v.1 := mem_filter.mpr ⟨hv, rfl, heq⟩
        apply mem_union_right
        cases hh : v.1
        · exact mem_union_left _ (hh ▸ hmem)
        · exact mem_union_right _ (hh ▸ hmem)
      · have hmem : v ∈ C v.1 := mem_filter.mpr ⟨hv, rfl, hgt⟩
        apply mem_union_left
        apply mem_union_right
        cases hh : v.1
        · exact mem_union_left _ (hh ▸ hmem)
        · exact mem_union_right _ (hh ▸ hmem)
    have h1 := card_le_card hsub
    have h2 := card_union_le (S ∪ (C false ∪ C true)) (E false ∪ E true)
    have h3 := card_union_le S (C false ∪ C true)
    have h4 := card_union_le (C false) (C true)
    have h5 := card_union_le (E false) (E true)
    omega
  have hEvisit (j : Bool) : (E j).card ≤ ((w j).visits (s j)).card := by
    apply card_le_card_of_injOn (fun v : Vertex => v.2)
    · intro v hv
      obtain ⟨hv, hj, hq⟩ := hE hv
      obtain ⟨hv, _⟩ := hL hv
      obtain ⟨h1, h2⟩ := mem_vertices.mp hv
      change (w v.1).height v.2 = s j at hq
      rw [hj] at h2 hq
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, hq⟩
    · intro v hv z hz hh
      exact Prod.ext ((hE hv).2.1.trans (hE hz).2.1.symm) hh
  have hElevel (j : Bool) (hj : 0 < (E j).card) : s j ≤ b := by
    obtain ⟨v, hv⟩ := card_pos.mp hj
    rw [← (hE hv).2.2]
    exact (hL (hE hv).1).2
  have hEneg (j : Bool) (hj : s j < 0) (hn : 0 < (E j).card) :
      ((E j).card : ℤ) ≤ ((w j).down : ℤ) + s j + 1 := by
    have hvisit := hEvisit j
    have hbound := (hw j).visitsNeg hj (card_pos.mp (lt_of_lt_of_le hn hvisit))
    omega
  have hEnonpos (j : Bool) (hj : s j ≤ 0) : (E j).card ≤ (w j).down := by
    by_cases hn : 0 < (E j).card
    · obtain hh | hh := hj.lt_or_eq
      · have := hEneg j hh hn
        omega
      · have hvisit := hEvisit j
        rw [hh] at hvisit
        exact hvisit.trans ((hw j).visitsZero.trans (min_le_right _ _))
    · omega
  have hAdata {p : Vertex × Vertex} (hp : p ∈ A) :
      p.1.2 = cutFirst (w p.1.1) (level w p.1) ∧
      0 < level w p.1 ∧ level w p.1 ≤ b ∧ level w p.1 < s p.1.1 := by
    obtain ⟨hpu, hps⟩ := mem_inter.mp hp
    obtain ⟨u, hu, hueq⟩ := mem_image.mp hpu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hps
    have hfirst := (hUdata hu).2
    rw [hueq] at hfirst
    exact ⟨hfirst.1, hfirst.2, (hL (hS hv).1).2, (hS hv).2⟩
  have hBmem {p : Vertex × Vertex} (hp : p ∈ B) (j : Bool) : p ∈ CI j := by
    obtain ⟨hp0, hp1⟩ := mem_inter.mp hp
    cases j <;> assumption
  have hBdata {p : Vertex × Vertex} (hp : p ∈ B) (j : Bool) :
      (onWalk j p).1 = j ∧ (onWalk j p).2 = cutFirst (w j) (level w (onWalk j p)) ∧
      0 < level w (onWalk j p) ∧ level w (onWalk j p) ≤ b ∧
      s j < level w (onWalk j p) := by
    obtain ⟨v, hv, hvp⟩ := mem_image.mp (hBmem hp j)
    obtain ⟨u, hu, hup⟩ := mem_image.mp (hBmem hp (!j))
    have hown := (hCdata hv).2.2.2.1
    rw [hvp] at hown
    have hother' := (hCdata hu).2.2.2.2
    rw [hup, Bool.not_not] at hother'
    exact ⟨hown ▸ (hC hv).2.1, hother'.1, hother'.2,
      hown ▸ (hL (hC hv).1).2, hown ▸ (hC hv).2.2⟩
  have hpairs (hcharge : A.card + B.card + (E false).card + (E true).card ≤
      if a ≤ 0 ∨ 0 ≤ b then r else r + 1) :
      U.card + L.card ≤ (cutShell w a b).card + (if a ≤ 0 ∨ 0 ≤ b then r else r + 1) := by
    omega
  apply hpairs
  by_cases hbpos : 0 < b
  · have hbnonneg : 0 ≤ b := by omega
    simp only [hbnonneg, or_true, if_true]
    let j : Bool := if 0 < s false then false else true
    have hj (k : Bool) (hk : 0 < s k) : k = j := by
      cases k
      · simp [j, hk]
      · have hn : ¬ 0 < s false := by omega
        simp [j, hn]
    let D := Icc (1 : ℤ) b
    let DA := D.filter (fun q => q < s j)
    let DB := D.filter (fun q => s j < q)
    let DE := D.filter (fun q => q = s j)
    have hAcard : A.card ≤ DA.card := by
      apply card_le_card_of_injOn (fun p : Vertex × Vertex => level w p.1)
      · intro p hp
        obtain ⟨_, hpos, hle, hlt⟩ := hAdata hp
        have hpj := hj p.1.1 (by omega)
        rw [hpj] at hlt
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Int.add_one_le_iff.mpr hpos, hle⟩, hlt⟩
      · intro p hp z hz hlevel
        change level w p.1 = level w z.1 at hlevel
        obtain ⟨hpfirst, hppos, _, hplt⟩ := hAdata hp
        obtain ⟨hzfirst, hzpos, _, hzlt⟩ := hAdata hz
        have hpj := hj p.1.1 (by omega)
        have hzj := hj z.1.1 (by omega)
        have hw' := hpj.trans hzj.symm
        have hfirst : p.1.2 = z.1.2 := by rw [hpfirst, hzfirst, hw', hlevel]
        have hrec {x : Vertex × Vertex} (hx : x ∈ A) : fs x.1 = x := by
          obtain ⟨v, _, rfl⟩ := mem_image.mp (mem_inter.mp hx).2
          rfl
        exact (hrec hp).symm.trans ((congrArg fs (Prod.ext hw' hfirst)).trans (hrec hz))
    have hBcard : B.card ≤ DB.card := by
      apply card_le_card_of_injOn (fun p : Vertex × Vertex => level w (onWalk j p))
      · intro p hp
        obtain ⟨_, _, hpos, hle, hgt⟩ := hBdata hp j
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Int.add_one_le_iff.mpr hpos, hle⟩, hgt⟩
      · intro p hp z hz hlevel
        change level w (onWalk j p) = level w (onWalk j z) at hlevel
        have hsame : onWalk j p = onWalk j z := by
          obtain ⟨hpj, hpfirst, _, _, _⟩ := hBdata hp j
          obtain ⟨hzj, hzfirst, _, _, _⟩ := hBdata hz j
          exact Prod.ext (hpj.trans hzj.symm) (by rw [hpfirst, hzfirst, hlevel])
        have hrec {x : Vertex × Vertex} (hx : x ∈ B) : fc j (onWalk j x) = x := by
          obtain ⟨v, hv, rfl⟩ := mem_image.mp (hBmem hx j)
          rw [(hCdata hv).2.2.2.1]
        exact (hrec hp).symm.trans ((congrArg (fc j) hsame).trans (hrec hz))
    have hD : DA.card + DB.card + DE.card ≤ b.toNat := by
      have hab : Disjoint DA DB := disjoint_filter.mpr fun q _ hlt hgt =>
        (lt_asymm hlt hgt).elim
      have heab : Disjoint (DA ∪ DB) DE := by
        rw [disjoint_left]
        intro q hq hqe
        have heq := (mem_filter.mp hqe).2
        rcases mem_union.mp hq with hq | hq
        · exact (lt_irrefl _ (heq ▸ (mem_filter.mp hq).2)).elim
        · exact (lt_irrefl _ (heq ▸ (mem_filter.mp hq).2)).elim
      have hsub : (DA ∪ DB) ∪ DE ⊆ D := by
        intro q hq
        rcases mem_union.mp hq with hq | hq
        · rcases mem_union.mp hq with hq | hq <;> exact (mem_filter.mp hq).1
        · exact (mem_filter.mp hq).1
      have hc := card_le_card hsub
      rw [card_union_of_disjoint heab, card_union_of_disjoint hab] at hc
      have hd : D.card = b.toNat := by dsimp [D]; rw [Int.card_Icc]; congr 1; omega
      exact hd ▸ hc
    have hEcard (k : Bool) : (E k).card ≤ (w k).down + (if k = j then DE.card else 0) := by
      by_cases hpos : 0 < s k
      · by_cases hn : 0 < (E k).card
        · have hkj := hj k hpos
          have hlev := hElevel k hn
          have hDmem : s j ∈ DE := by
            rw [hkj] at hpos hlev
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hlev⟩, rfl⟩
          have hDpos := card_pos.mpr ⟨s j, hDmem⟩
          have hbound := (hEvisit k).trans ((hw k).visitsAnyDown (s k))
          simp only [hkj, if_true]
          rw [hkj] at hbound
          omega
        · omega
      · have := hEnonpos k (by omega)
        omega
    have hE0 := hEcard false
    have hE1 := hEcard true
    have hbcast := Int.toNat_of_nonneg hbnonneg
    cases hj' : j <;> simp [hj'] at hE0 hE1 <;> omega
  · have hbnonpos : b ≤ 0 := by omega
    have hzeroA : A.card = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨p, hp⟩ := card_pos.mp h
      obtain ⟨_, hpos, hle, _⟩ := hAdata hp
      omega
    have hzeroB : B.card = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨p, hp⟩ := card_pos.mp h
      obtain ⟨_, _, hpos, hle, _⟩ := hBdata hp false
      omega
    by_cases hbzero : b = 0
    · have hEcount (k : Bool) : (E k).card ≤ (w k).down := by
        by_cases hn : 0 < (E k).card
        · exact hEnonpos k (by have := hElevel k hn; omega)
        · omega
      have hE0 := hEcount false
      have hE1 := hEcount true
      simp [hbzero]
      omega
    · have hbneg : b < 0 := by omega
      have hn0 : ¬(a ≤ 0 ∨ 0 ≤ b) := by omega
      simp only [hn0, if_false]
      by_cases h0 : 0 < (E false).card <;> by_cases h1 : 0 < (E true).card
      · have hl0 := hElevel false h0
        have hl1 := hElevel true h1
        have hE0 := hEneg false (by omega) h0
        have hE1 := hEneg true (by omega) h1
        omega
      · have hl0 := hElevel false h0
        have hE0 := hEneg false (by omega) h0
        omega
      · have hl1 := hElevel true h1
        have hE1 := hEneg true (by omega) h1
        omega
      · omega

end HammingThree

namespace HammingThree

open Finset

namespace OneCut

private def heights (w : Walk) : Finset ℤ := (range (w.last + 1)).image w.height

private theorem mem_heights {w : Walk} {q : ℤ} : q ∈ heights w ↔ ∃ i ≤ w.last, w.height i = q := by
  simp [heights]

private theorem heights_nonempty (w : Walk) : (heights w).Nonempty :=
  ⟨0, mem_heights.mpr ⟨0, Nat.zero_le _, w.start⟩⟩

private def top (w : Walk) : ℤ := (heights w).max' (heights_nonempty w)

private def bottom (w : Walk) : ℤ := (heights w).min' (heights_nonempty w)

private theorem le_top {w : Walk} {i : ℕ} (hi : i ≤ w.last) : w.height i ≤ top w :=
  le_max' _ _ (mem_heights.mpr ⟨i, hi, rfl⟩)

private theorem bottom_le {w : Walk} {i : ℕ} (hi : i ≤ w.last) : bottom w ≤ w.height i :=
  min'_le _ _ (mem_heights.mpr ⟨i, hi, rfl⟩)

private theorem top_nonneg (w : Walk) : 0 ≤ top w := by
  simpa only [w.start] using le_top (w := w) (Nat.zero_le w.last)

private theorem top_attained (w : Walk) : ∃ i ≤ w.last, w.height i = top w :=
  mem_heights.mp (max'_mem _ _)

private theorem bottom_attained (w : Walk) : ∃ i ≤ w.last, w.height i = bottom w :=
  mem_heights.mp (min'_mem _ _)

private theorem mem_visits {w : Walk} {q : ℤ} {i : ℕ} :
    i ∈ w.visits q ↔ 1 ≤ i ∧ i ≤ w.last ∧ w.height i = q := by
  simp [Walk.visits, and_assoc]

private def first (w : Walk) (q : ℤ) : ℕ :=
  if h : (w.visits q).Nonempty then (w.visits q).min' h else 0

private theorem first_mem {w : Walk} {q : ℤ} (h : (w.visits q).Nonempty) :
    first w q ∈ w.visits q := by
  rw [first, dif_pos h]
  exact min'_mem _ _

private theorem first_le {w : Walk} {q : ℤ} {i : ℕ} (h : i ∈ w.visits q) : first w q ≤ i := by
  rw [first, dif_pos ⟨i, h⟩]
  exact min'_le _ _ h

private theorem positive_visits {w : Walk} (hw : WalkFacts w) {q : ℤ}
    (hq : 0 < q) (hlt : q ≤ top w) : (w.visits q).Nonempty := by
  obtain ⟨i, hi, hlevel⟩ := top_attained w
  have hiz : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    rw [this, w.start] at hlevel
    omega
  rcases eq_or_lt_of_le hlt with heq | hlt
  · exact ⟨i, mem_visits.mpr ⟨hiz, hi, hlevel.trans heq.symm⟩⟩
  · obtain ⟨j, hj, hji, hjq⟩ := hw.cross hiz (hi.trans w.last_le)
      (Or.inl ⟨by simpa only [w.start] using hq, hlevel ▸ hlt⟩)
    exact ⟨j, mem_visits.mpr ⟨hj, (Nat.le_of_lt hji).trans hi, hjq⟩⟩

private theorem end_le (w : Walk) : w.lastHeight ≤ top w + 1 := by
  have htop := le_top (w := w) (i := w.last) le_rfl
  have hlen : w.len = w.last ∨ w.len = w.last + 1 := by
    have := w.last_le
    have := w.len_le
    omega
  rcases hlen with h | h
  · simpa only [Walk.lastHeight, h] using htop.trans (show top w ≤ top w + 1 by omega)
  · have hstep := w.step w.last (by omega)
    rw [Walk.lastHeight, h]
    omega

private theorem end_eq (w : Walk) (he : w.lastHeight = top w + 1) :
    w.height w.last = top w ∧ w.up = w.before true w.last + 1 := by
  have htop := le_top (w := w) (i := w.last) le_rfl
  have hlen : w.len = w.last + 1 := by
    have := w.last_le
    have := w.len_le
    unfold Walk.lastHeight at he
    by_contra! h
    have h' : w.len = w.last := by omega
    rw [h'] at he
    omega
  have hstep := w.step w.last (by omega)
  rw [Walk.lastHeight, hlen] at he
  have hup : w.height (w.last + 1) = w.height w.last + 1 := by omega
  refine ⟨by omega, ?_⟩
  rw [← w.before_up, hlen, w.before_succ]
  simp [hup]

private theorem budget (w : Walk) (c : ℤ) (hc : c ≤ -1) {n : ℕ}
    (hln : w.last ≤ n) (hn : n ≤ w.len) (he : c ≤ w.height n) :
    top w + max 0 (c - bottom w + 1) ≤
      (w.before true n : ℤ) + (if w.height n = c then 1 else 0) := by
  obtain ⟨i, hi, hti⟩ := top_attained w
  obtain ⟨j, hj, htj⟩ := bottom_attained w
  have hile := hi.trans hln
  have hjle := hj.trans hln
  have hpi := w.before_mono true hile
  have hstart := w.rise_le_up (i := 0) (Nat.zero_le i) (hile.trans hn)
  have hz : w.before true 0 = 0 := by simp [Walk.before]
  rw [w.start, hz, hti] at hstart
  by_cases hR : c - bottom w + 1 ≤ 0
  · rw [max_eq_left hR]
    split <;> omega
  · rw [max_eq_right (by omega)]
    rcases le_total j i with hji | hij
    · have hclimb := w.rise_le_up hji (hile.trans hn)
      rw [hti, htj] at hclimb
      split <;> omega
    · have htail := w.rise_le_up hjle hn
      rw [htj] at htail
      have hpij := w.before_mono true hij
      split <;> omega

private theorem sum_budget (w : Bool → Walk) (b : ℤ) (hb : b ≤ -3)
    (he : (w false).lastHeight + (w true).lastHeight = 1 + b) :
    (top (w false) + max 0 (b - top (w true) - bottom (w false) + 1)) +
      (top (w true) + max 0 (b - top (w false) - bottom (w true) + 1)) ≤
      ((w false).up : ℤ) + (w true).up := by
  let c (i : Bool) := b - top (w (!i))
  let amount (i : Bool) := top (w i) + max 0 (c i - bottom (w i) + 1)
  have hc (i : Bool) : c i ≤ -1 := by
    have := top_nonneg (w (!i))
    dsimp [c]
    omega
  have htotal (i : Bool) : (w i).lastHeight + (w (!i)).lastHeight = 1 + b := by
    cases i <;> simp <;> omega
  have hge (i : Bool) : c i ≤ (w i).lastHeight := by
    have := end_le (w (!i))
    have := htotal i
    dsimp [c]
    omega
  have hbudget (i : Bool) : amount i ≤ ((w i).up : ℤ) +
      (if (w i).lastHeight = c i then 1 else 0) := by
    rw [← (w i).before_up]
    exact budget (w i) (c i) (hc i) (w i).last_le le_rfl (hge i)
  -- A tight endpoint on one walk forces an excluded final up-step on the other.
  have hshort (i : Bool) (h : (w i).lastHeight = c i) :
      amount (!i) + 1 ≤ ((w (!i)).up : ℤ) := by
    have ht := htotal i
    have hend : (w (!i)).lastHeight = top (w (!i)) + 1 := by
      dsimp [c] at h
      omega
    obtain ⟨hlast, hup⟩ := end_eq (w (!i)) hend
    have hlt : c (!i) < (w (!i)).height (w (!i)).last := by
      have := hc (!i)
      have := top_nonneg (w (!i))
      omega
    have hcut := budget (w (!i)) (c (!i)) (hc (!i)) le_rfl (w (!i)).last_le (le_of_lt hlt)
    rw [if_neg (ne_of_gt hlt), add_zero] at hcut
    change amount (!i) ≤ ((w (!i)).before true (w (!i)).last : ℤ) at hcut
    omega
  change amount false + amount true ≤ ((w false).up : ℤ) + (w true).up
  by_cases hf : (w false).lastHeight = c false
  · have hs := hshort false hf
    have hbf := hbudget false
    rw [if_pos hf] at hbf
    change amount true + 1 ≤ ((w true).up : ℤ) at hs
    omega
  · by_cases ht : (w true).lastHeight = c true
    · have hs := hshort true ht
      have hbt := hbudget true
      rw [if_pos ht] at hbt
      change amount false + 1 ≤ ((w false).up : ℤ) at hs
      omega
    · have hbf := hbudget false
      have hbt := hbudget true
      rw [if_neg hf] at hbf
      rw [if_neg ht] at hbt
      omega

end OneCut

open OneCut in
private theorem cutBound_one (w : Bool → Walk) (b : ℤ) (hb : b ≤ -3)
    (he : (w false).lastHeight + (w true).lastHeight = 1 + b)
    (hw : ∀ j, WalkFacts (w j)) :
    (cutUpper w 1).card + (cutLower w b).card ≤
      (cutShell w 1 b).card + ((w false).up + (w true).up) := by
  classical
  let s := cutUpper w 1 ∪ cutLower w b
  let f (v : Vertex) : ℕ := first (w v.1) (level w v)
  let positiveLevel (v : Vertex) : ℤ := b + 1 - level w v
  let partner (v : Vertex) : Vertex := (!v.1, first (w (!v.1)) (positiveLevel v))
  let crossPair (v : Vertex) : Vertex × Vertex := if v.1 then (partner v, v) else (v, partner v)
  let pick (p : Vertex × Vertex) : Vertex := if level w p.1 ≤ b then p.1 else p.2
  let paid (v : Vertex) : Prop := f v < v.2 ∨ (level w v ≤ b ∧ positiveLevel v ≤ top (w (!v.1)))
  let pair (v : Vertex) : Vertex × Vertex := if f v < v.2 then ((v.1, f v), v) else crossPair v
  let rest := s.filter (fun v => ¬ paid v)
  have hs {v : Vertex} (hv : v ∈ s) : v ∈ vertices w ∧ (1 ≤ level w v ∨ level w v ≤ b) := by
    rcases mem_union.mp hv with h | h
    · exact ⟨(mem_filter.mp h).1, Or.inl (mem_filter.mp h).2⟩
    · exact ⟨(mem_filter.mp h).1, Or.inr (mem_filter.mp h).2⟩
  have hf {v : Vertex} (h : v ∈ vertices w) :
      f v ≤ v.2 ∧ (v.1, f v) ∈ vertices w ∧ level w (v.1, f v) = level w v := by
    obtain ⟨hv, hlast⟩ := mem_vertices.mp h
    have hvisit : v.2 ∈ (w v.1).visits (level w v) := mem_visits.mpr ⟨hv, hlast, rfl⟩
    obtain ⟨hi, hj, hh⟩ := mem_visits.mp (first_mem ⟨_, hvisit⟩)
    exact ⟨first_le hvisit, mem_vertices.mpr ⟨hi, hj⟩, hh⟩
  have hcross {v : Vertex} (hv : v ∈ vertices w) (hl : level w v ≤ b)
      (hp : positiveLevel v ≤ top (w (!v.1))) :
      crossPair v ∈ cutShell w 1 b ∧ (crossPair v).1.1 ≠ (crossPair v).2.1 ∧
        pick (crossPair v) = v := by
    have hpos : 0 < positiveLevel v := by dsimp [positiveLevel]; omega
    obtain ⟨hi, hj, hlevel⟩ := mem_visits.mp (first_mem (positive_visits (hw (!v.1)) hpos hp))
    have ho : partner v ∈ vertices w := mem_vertices.mpr ⟨hi, hj⟩
    have hoLevel : level w (partner v) = positiveLevel v := hlevel
    have hoHigh : ¬ level w (partner v) ≤ b := by omega
    have hsum : level w v + level w (partner v) = b + 1 := by
      dsimp [positiveLevel] at hoLevel
      omega
    have hsum' : level w (partner v) + level w v = b + 1 := by omega
    have hflag : (partner v).1 = !v.1 := rfl
    cases htag : v.1
    · simp [crossPair, htag, pick, cutShell, hv, ho, hl, hsum, hflag]
    · simp [crossPair, htag, pick, cutShell, hv, ho, hoHigh, hsum', hflag]
  have hpaid {v : Vertex} (hv : v ∈ s.filter paid) : pair v ∈ cutShell w 1 b := by
    obtain ⟨hvs, hpay⟩ := mem_filter.mp hv
    obtain ⟨hvertex, _⟩ := hs hvs
    by_cases hrepeat : f v < v.2
    · obtain ⟨_, hfirst, hlevel⟩ := hf hvertex
      simp only [pair, if_pos hrepeat, cutShell, mem_filter, mem_product]
      exact ⟨⟨hfirst, hvertex⟩, Or.inl ⟨True.intro, hrepeat, by simp [hlevel]⟩⟩
    · simp only [pair, if_neg hrepeat]
      obtain ⟨hl, hp⟩ := hpay.resolve_left hrepeat
      exact (hcross hvertex hl hp).1
  have hrecover {v : Vertex} (hv : v ∈ s.filter paid) :
      (if (pair v).1.1 = (pair v).2.1 then (pair v).2 else pick (pair v)) = v := by
    obtain ⟨hvs, hpay⟩ := mem_filter.mp hv
    by_cases hrepeat : f v < v.2
    · simp [pair, hrepeat]
    · obtain ⟨hl, hp⟩ := hpay.resolve_left hrepeat
      obtain ⟨_, hne, hpick⟩ := hcross (hs hvs).1 hl hp
      simp [pair, hrepeat, hne, hpick]
  have hpCard : (s.filter paid).card ≤ (cutShell w 1 b).card :=
    card_le_card_of_injOn pair (fun _ hv => hpaid hv) (fun _ hx _ hy hxy => by
      rw [← hrecover hx, ← hrecover hy, hxy])
  have hrest (j : Bool) : ((rest.filter (fun v => v.1 = j)).card : ℤ) ≤
      top (w j) + max 0 (b - top (w (!j)) - bottom (w j) + 1) := by
    let t := Icc 1 (top (w j)) ∪ Icc (bottom (w j)) (b - top (w (!j)))
    have hfirst {v : Vertex} (hv : v ∈ rest) : v.2 = f v := by
      obtain ⟨hvs, hnp⟩ := mem_filter.mp hv
      have hle := (hf (hs hvs).1).1
      have hge : ¬ f v < v.2 := fun h => hnp (Or.inl h)
      omega
    have hcard : (rest.filter (fun v => v.1 = j)).card ≤ t.card := by
      refine card_le_card_of_injOn (level w) ?_ ?_
      · intro v hv
        obtain ⟨hvr, htag⟩ := mem_filter.mp hv
        obtain ⟨hvs, hnp⟩ := mem_filter.mp hvr
        obtain ⟨hvertex, hu | hl⟩ := hs hvs
        · have htop : level w v ≤ top (w v.1) := le_top (mem_vertices.mp hvertex).2
          exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hu, htag ▸ htop⟩))
        · have hbot : bottom (w v.1) ≤ level w v := bottom_le (mem_vertices.mp hvertex).2
          have hn : ¬ positiveLevel v ≤ top (w (!v.1)) := fun h => hnp (Or.inr ⟨hl, h⟩)
          dsimp [positiveLevel] at hn
          rw [htag] at hbot hn
          exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨hbot, by omega⟩))
      · intro u hu v hv huv
        obtain ⟨hur, hut⟩ := mem_filter.mp hu
        obtain ⟨hvr, hvt⟩ := mem_filter.mp hv
        apply Prod.ext (hut.trans hvt.symm)
        rw [hfirst hur, hfirst hvr]
        simp only [f, hut, hvt, huv]
    have hcard' : (t.card : ℤ) ≤ (Icc 1 (top (w j))).card +
        ((Icc (bottom (w j)) (b - top (w (!j)))).card : ℤ) := by
      exact_mod_cast card_union_le (Icc 1 (top (w j))) (Icc (bottom (w j)) (b - top (w (!j))))
    have htopCard : ((Icc 1 (top (w j))).card : ℤ) = top (w j) := by
      have hle : (1 : ℤ) ≤ top (w j) + 1 := by
        have := top_nonneg (w j)
        omega
      rw [Int.card_Icc_of_le 1 (top (w j)) hle]
      omega
    have hbotCard : ((Icc (bottom (w j)) (b - top (w (!j)))).card : ℤ) =
        max 0 (b - top (w (!j)) - bottom (w j) + 1) := by
      rw [Int.card_Icc]
      omega
    rw [htopCard, hbotCard] at hcard'
    exact (Int.ofNat_le.mpr hcard).trans hcard'
  have hrestCard : rest.card ≤ (w false).up + (w true).up := by
    have hpart := card_filter_add_card_filter_not (s := rest) (fun v => v.1 = false)
    have htrue (v : Vertex) : (¬ v.1 = false) ↔ v.1 = true := by cases v.1 <;> simp
    simp only [htrue] at hpart
    have h0 := hrest false
    have h1 := hrest true
    have hsum := sum_budget w b hb he
    simp only [Bool.not_false, Bool.not_true] at h0 h1
    omega
  have hdisjoint : Disjoint (cutUpper w 1) (cutLower w b) := by
    refine disjoint_left.mpr ?_
    intro v hu hl
    have h1 := (mem_filter.mp hu).2
    have h2 := (mem_filter.mp hl).2
    omega
  have htotal := card_filter_add_card_filter_not (s := s) paid
  have hsCard : s.card = (cutUpper w 1).card + (cutLower w b).card := card_union_of_disjoint hdisjoint
  change (s.filter paid).card + rest.card = s.card at htotal
  omega

end HammingThree

namespace HammingThree

open Finset

private noncomputable def npHit (x : Walk) (start : ℕ) (q : ℤ) : ℕ :=
  let hits := (x.visits q).filter (fun t => start < t)
  if h : hits.Nonempty then hits.min' h else 0

private theorem np_hit_spec {x : Walk} {start t : ℕ} {q : ℤ}
    (ht : t ∈ x.visits q) (hst : start < t) :
    npHit x start q ∈ x.visits q ∧ start < npHit x start q ∧ npHit x start q ≤ t := by
  classical
  let hits := (x.visits q).filter (fun n => start < n)
  have hmem : t ∈ hits := Finset.mem_filter.mpr ⟨ht, hst⟩
  have hne : hits.Nonempty := ⟨t, hmem⟩
  have hmin : npHit x start q = hits.min' hne := by simp [npHit, hits, hne]
  rw [hmin]
  exact ⟨(Finset.mem_filter.mp (hits.min'_mem hne)).1,
    (Finset.mem_filter.mp (hits.min'_mem hne)).2, hits.min'_le _ hmem⟩

private theorem np_mem_visits {x : Walk} {q : ℤ} {t : ℕ} :
    t ∈ x.visits q ↔ 1 ≤ t ∧ t ≤ x.last ∧ x.height t = q := by
  simp [Walk.visits, Finset.mem_Icc, and_assoc]

private theorem np_hit_vertex {w : Bool → Walk} {j : Bool} {start : ℕ} {q : ℤ}
    (h : ∃ t, 1 ≤ t ∧ t ≤ (w j).last ∧ (w j).height t = q ∧ start < t) :
    (j, npHit (w j) start q) ∈ vertices w ∧ start < npHit (w j) start q ∧
      level w (j, npHit (w j) start q) = q := by
  obtain ⟨t, hp, hl, hq, hs⟩ := h
  obtain ⟨hit, hstart, _⟩ := np_hit_spec (np_mem_visits.mpr ⟨hp, hl, hq⟩) hs
  obtain ⟨h1, h2, h3⟩ := np_mem_visits.mp hit
  exact ⟨mem_vertices.mpr ⟨h1, h2⟩, hstart, h3⟩

private def npThresh (w : Bool → Walk) (a : ℤ) (j : Bool) : ℤ :=
  (w j).lastHeight + (1 - a)

private noncomputable def npMarked (w : Bool → Walk) (a K : ℤ) (c : Bool) : Finset Vertex := by
  classical
  exact (cutUpper w a).filter fun v => v.1 = c ∧ level w v ≤ K ∧
    v.2 = npHit (w c) 0 (level w v)

private noncomputable def npAssign (w : Bool → Walk) (a b : ℤ) (v : Vertex) : Vertex × Vertex :=
  let q := level w v
  if q ≤ b then ((v.1, npHit (w v.1) 0 (q + (1 - a))), v)
  else if q < npThresh w a v.1 then
    let u := (!v.1, npHit (w (!v.1)) 0 (b + 1 - q))
    if v.1 then (u, v) else (v, u)
  else (v, (v.1, npHit (w v.1) v.2 (q - (1 - a))))

private theorem np_cross_hit {w : Bool → Walk} (hw : ∀ j, WalkFacts (w j))
    {q : ℤ} {j : Bool} (hq : (w j).lastHeight < q) (h0 : q < 0) :
    (j, npHit (w j) 0 q) ∈ vertices w ∧ level w (j, npHit (w j) 0 q) = q := by
  have hn : 0 < (w j).len := by
    by_contra! h
    have hz : (w j).len = 0 := by omega
    have hh : (w j).lastHeight = 0 := by simp [Walk.lastHeight, hz, (w j).start]
    omega
  obtain ⟨t, ht, hlen, heq⟩ := (hw j).cross (q := q) hn le_rfl
    (Or.inr ⟨hq, by simpa only [(w j).start] using h0⟩)
  obtain ⟨hv, _, hh⟩ := np_hit_vertex (w := w) (j := j) (start := 0)
    ⟨t, by omega, by have := (w j).len_le; omega, heq, ht⟩
  exact ⟨hv, hh⟩

private theorem np_lower_shape {w : Bool → Walk} {a b : ℤ}
    (hw : ∀ j, WalkFacts (w j)) (ha : a ≤ 0) (hgap : 4 ≤ a - b)
    {v : Vertex} (hv : v ∈ cutLower w b) :
    let p := npAssign w a b v
    p ∈ cutShell w a b ∧ p.2 = v ∧ p.1.1 = v.1 ∧
      level w p.1 = level w v + (1 - a) ∧
      p.1.2 = npHit (w v.1) 0 (level w p.1) := by
  obtain ⟨hv, hq⟩ : v ∈ vertices w ∧ level w v ≤ b := Finset.mem_filter.mp hv
  obtain ⟨hv0, hvl⟩ := mem_vertices.mp hv
  have hvl' := (w v.1).last_le
  have hq0 : level w v + (1 - a) < 0 := by omega
  have hqv : (w v.1).height v.2 < level w v + (1 - a) := by
    change level w v < _
    omega
  obtain ⟨t, ht, htv, hqt⟩ := (hw v.1).cross (q := level w v + (1 - a))
    (show 0 < v.2 by omega) (show v.2 ≤ (w v.1).len by omega)
    (Or.inr ⟨hqv, by simpa only [(w v.1).start] using hq0⟩)
  let u : Vertex := (v.1, npHit (w v.1) 0 (level w v + (1 - a)))
  obtain ⟨hu, _, huq⟩ := np_hit_vertex (w := w) (j := v.1) (start := 0)
    ⟨t, by omega, by omega, hqt, ht⟩
  have hu_le := (np_hit_spec (start := 0)
    (np_mem_visits.mpr ⟨show 1 ≤ t by omega, show t ≤ (w v.1).last by omega, hqt⟩) ht).2.2
  have hpair : (u, v) ∈ cutShell w a b := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
      Or.inl ⟨rfl, show u.2 < v.2 by dsimp [u]; omega,
        show level w v - level w u = a - 1 by change level w u = _ at huq; omega⟩⟩
  have hassign : npAssign w a b v = (u, v) := by simp [npAssign, hq, u]
  dsimp only
  rw [hassign]
  exact ⟨hpair, rfl, rfl, huq, by change level w u = _ at huq; simp [u, huq]⟩

private theorem np_later_shape {w : Bool → Walk} {a b : ℤ}
    (hw : ∀ j, WalkFacts (w j)) (ha : a ≤ 0) (hgap : 4 ≤ a - b)
    {v : Vertex} (hv : v ∈ cutUpper w a) (hq : npThresh w a v.1 < level w v) :
    let p := npAssign w a b v
    p ∈ cutShell w a b ∧ p.1 = v ∧ p.2.1 = v.1 := by
  obtain ⟨hv, hqa⟩ : v ∈ vertices w ∧ a ≤ level w v := Finset.mem_filter.mp hv
  obtain ⟨hv0, hvl⟩ := mem_vertices.mp hv
  have hwlen := (w v.1).last_le
  have he : (w v.1).lastHeight < level w v - (1 - a) := by
    dsimp [npThresh] at hq
    omega
  have hi : v.2 < (w v.1).len := by
    by_contra! h
    have hz : v.2 = (w v.1).len := by omega
    have hlevel : level w v = (w v.1).lastHeight := by
      change (w v.1).height v.2 = (w v.1).height (w v.1).len
      rw [hz]
    omega
  have hqv : level w v - (1 - a) < (w v.1).height v.2 := by
    change _ < level w v
    omega
  obtain ⟨t, hvt, htl, htq⟩ := (hw v.1).cross (q := level w v - (1 - a))
    hi le_rfl (Or.inr ⟨he, hqv⟩)
  let u : Vertex := (v.1, npHit (w v.1) v.2 (level w v - (1 - a)))
  obtain ⟨hu, hut, huq⟩ := np_hit_vertex (w := w) (j := v.1) (start := v.2)
    ⟨t, by omega, by have := (w v.1).len_le; omega, htq, hvt⟩
  have hpair : (v, u) ∈ cutShell w a b := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hv, hu⟩,
      Or.inl ⟨rfl, hut, show level w u - level w v = a - 1 by change level w u = _ at huq; omega⟩⟩
  have hassign : npAssign w a b v = (v, u) := by
    simp [npAssign, show ¬level w v ≤ b by omega, not_lt.mpr hq.le, u]
  dsimp only
  rw [hassign]
  exact ⟨hpair, rfl, rfl⟩

private theorem np_cross_shape {w : Bool → Walk} {a b : ℤ}
    (hw : ∀ j, WalkFacts (w j)) (he : (w false).lastHeight + (w true).lastHeight = a + b)
    (hgap : 4 ≤ a - b) {v : Vertex} (hv : v ∈ cutUpper w a)
    (hq : level w v < npThresh w a v.1) :
    let p := npAssign w a b v
    p ∈ cutShell w a b ∧ p.1.1 = false ∧ p.2.1 = true ∧
      level w p.1 + level w p.2 = b + 1 ∧
      ((p.1 = v ∧ p.2.2 = npHit (w true) 0 (level w p.2)) ∨
       (p.2 = v ∧ p.1.2 = npHit (w false) 0 (level w p.1))) := by
  obtain ⟨hv, hqa⟩ : v ∈ vertices w ∧ a ≤ level w v := Finset.mem_filter.mp hv
  have hends : (w v.1).lastHeight + (w (!v.1)).lastHeight = a + b := by
    cases hvj : v.1 <;> simp [hvj] at * <;> omega
  have htarget : (w (!v.1)).lastHeight < b + 1 - level w v := by
    dsimp [npThresh] at hq
    omega
  obtain ⟨hu, huq⟩ := np_cross_hit hw htarget (show b + 1 - level w v < 0 by omega)
  have hn : ¬level w v ≤ b := by omega
  rcases v with ⟨j, t⟩
  cases j
  · let u : Vertex := (true, npHit (w true) 0 (b + 1 - level w (false, t)))
    change level w u = _ at huq
    have hs : level w (false, t) + level w u = b + 1 := by omega
    have hpair : ((false, t), u) ∈ cutShell w a b := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hv, hu⟩, Or.inr ⟨rfl, rfl, hs⟩⟩
    have hassign : npAssign w a b (false, t) = ((false, t), u) := by simp [npAssign, hn, hq, u]
    dsimp only
    rw [hassign]
    exact ⟨hpair, rfl, rfl, hs, Or.inl ⟨rfl, by simp [u, huq]⟩⟩
  · let u : Vertex := (false, npHit (w false) 0 (b + 1 - level w (true, t)))
    change level w u = _ at huq
    have hs : level w u + level w (true, t) = b + 1 := by omega
    have hpair : (u, (true, t)) ∈ cutShell w a b := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu, hv⟩, Or.inr ⟨rfl, rfl, hs⟩⟩
    have hassign : npAssign w a b (true, t) = (u, (true, t)) := by simp [npAssign, hn, hq, u]
    dsimp only
    rw [hassign]
    exact ⟨hpair, rfl, rfl, hs, Or.inr ⟨rfl, by simp [u, huq]⟩⟩

private noncomputable def npGood (w : Bool → Walk) (a K : ℤ) (c : Bool) : Finset Vertex :=
  ((cutUpper w a) \ npMarked w a K c).filter fun v => level w v ≠ npThresh w a v.1

private theorem np_good_spec {w : Bool → Walk} {a K : ℤ} {c : Bool} {v : Vertex}
    (hv : v ∈ npGood w a K c) :
    v ∈ cutUpper w a ∧ v ∉ npMarked w a K c ∧ level w v ≠ npThresh w a v.1 := by
  obtain ⟨hv, hneq⟩ := Finset.mem_filter.mp hv
  exact ⟨(Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2, hneq⟩

private theorem np_thresh_sum {w : Bool → Walk} {a b : ℤ}
    (he : (w false).lastHeight + (w true).lastHeight = a + b) (j : Bool) :
    npThresh w a j + npThresh w a (!j) = b + 2 - a := by
  cases j <;> simp [npThresh] <;> omega

private theorem np_assign_image {w : Bool → Walk} {a b : ℤ} {c : Bool}
    (hw : ∀ j, WalkFacts (w j)) (ha : a ≤ 0) (hgap : 4 ≤ a - b)
    (he : (w false).lastHeight + (w true).lastHeight = a + b)
    (hc : ∀ j, 0 < npThresh w a (!j) → j = c) :
    let domain := cutLower w b ∪ npGood w a (b + 1 - a) c
    (domain.image (npAssign w a b)) ⊆ cutShell w a b ∧
    (domain.image (npAssign w a b)).card = (cutLower w b).card + (npGood w a (b + 1 - a) c).card := by
  classical
  dsimp only
  let K := b + 1 - a
  let F := npAssign w a b
  let domain := cutLower w b ∪ npGood w a K c
  have haUpper {v} (hv : v ∈ npGood w a K c) : a ≤ level w v :=
    (Finset.mem_filter.mp (np_good_spec hv).1).2
  have hbLower {v} (hv : v ∈ cutLower w b) : level w v ≤ b := (Finset.mem_filter.mp hv).2
  have hshape {v} (hv : v ∈ domain) :
      F v ∈ cutShell w a b ∧
      ((v ∈ cutLower w b ∧ (F v).2 = v ∧ (F v).1.1 = v.1 ∧
            level w (F v).1 = level w v + (1 - a) ∧
            (F v).1.2 = npHit (w v.1) 0 (level w (F v).1)) ∨
        (v ∈ npGood w a K c ∧ npThresh w a v.1 < level w v ∧ (F v).1 = v ∧ (F v).2.1 = v.1) ∨
        (v ∈ npGood w a K c ∧ (F v).1.1 = false ∧ (F v).2.1 = true ∧
            level w (F v).1 + level w (F v).2 = b + 1 ∧
            (((F v).1 = v ∧ (F v).2.2 = npHit (w true) 0 (level w (F v).2)) ∨
              ((F v).2 = v ∧ (F v).1.2 = npHit (w false) 0 (level w (F v).1))))) := by
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨hpair, hform⟩ := np_lower_shape hw ha hgap hv
      exact ⟨hpair, Or.inl ⟨hv, hform⟩⟩
    · obtain ⟨hupper, _, hneq⟩ := np_good_spec hv
      rcases lt_or_gt_of_ne hneq with hcross | hlater
      · obtain ⟨hpair, hform⟩ := np_cross_shape hw he hgap hupper hcross
        exact ⟨hpair, Or.inr (Or.inr ⟨hv, hform⟩)⟩
      · obtain ⟨hpair, hform⟩ := np_later_shape hw ha hgap hupper hlater
        exact ⟨hpair, Or.inr (Or.inl ⟨hv, hlater, hform⟩)⟩
  have hfirst {v} (hv : v ∈ npGood w a K c) (hj : v.1 = c) (hq : level w v ≤ K)
      (ht : v.2 = npHit (w v.1) 0 (level w v)) : False :=
    (np_good_spec hv).2.1 (Finset.mem_filter.mpr ⟨(np_good_spec hv).1, hj, hq, by rwa [hj] at ht⟩)
  have hsame {u v : Vertex} {p : Vertex × Vertex}
      (hu : u ∈ cutLower w b) (hv : v ∈ npGood w a K c)
      (hpu : p.1.1 = u.1) (hpv : p.1 = v)
      (hlev : level w p.1 = level w u + (1 - a))
      (hmin : p.1.2 = npHit (w u.1) 0 (level w p.1))
      (hthresh : npThresh w a v.1 < level w v) : False := by
    rw [hpv] at hpu hlev hmin
    have hb := hbLower hu
    have hq : level w v ≤ K := by dsimp [K]; omega
    have hsum := np_thresh_sum he v.1
    have hj := hc v.1 (by dsimp [K] at hq; omega)
    exact hfirst hv hj hq (by rwa [hpu])
  have hcross {u v : Vertex} {p : Vertex × Vertex}
      (hu : u ∈ npGood w a K c) (hv : v ∈ npGood w a K c)
      (h1 : p.1.1 = false) (h2 : p.2.1 = true) (hs : level w p.1 + level w p.2 = b + 1)
      (hpu : p.1 = u) (hpv : p.2 = v)
      (hmu : p.1.2 = npHit (w false) 0 (level w p.1))
      (hmv : p.2.2 = npHit (w true) 0 (level w p.2)) : False := by
    rw [hpu] at h1 hmu
    rw [hpv] at h2 hmv
    rw [hpu, hpv] at hs
    have hau := haUpper hu
    have hav := haUpper hv
    cases hcj : c
    · exact hfirst hu (h1.trans hcj.symm) (by dsimp [K]; omega) (by rwa [h1])
    · exact hfirst hv (h2.trans hcj.symm) (by dsimp [K]; omega) (by rwa [h2])
  have hinj : Set.InjOn F (↑domain : Set Vertex) := by
    intro u hu v hv huv
    have hs1 := (hshape (show u ∈ domain from hu)).2
    have hs2 := (hshape (show v ∈ domain from hv)).2
    rw [← huv] at hs2
    rcases hs1 with ⟨hl₁, hp₁, hj₁, hq₁, hm₁⟩ | ⟨hg₁, ht₁, hp₁, hj₁⟩ | ⟨hg₁, hf₁, ht₁, hs₁, hc₁⟩
    · rcases hs2 with ⟨_, hp₂, _, _, _⟩ | ⟨hg₂, ht₂, hp₂, _⟩ | ⟨_, hf₂, ht₂, _, _⟩
      · exact hp₁.symm.trans hp₂
      · exact (hsame hl₁ hg₂ hj₁ hp₂ hq₁ hm₁ ht₂).elim
      · rw [hf₂] at hj₁
        have huj : u.1 = true := (congrArg Prod.fst hp₁).symm.trans ht₂
        rw [huj] at hj₁
        cases hj₁
    · rcases hs2 with ⟨hl₂, _, hj₂, hq₂, hm₂⟩ | ⟨_, _, hp₂, _⟩ | ⟨_, hf₂, ht₂, _, _⟩
      · exact (hsame hl₂ hg₁ hj₂ hp₁ hq₂ hm₂ ht₁).elim
      · exact hp₁.symm.trans hp₂
      · rw [ht₂] at hj₁
        have huj : u.1 = false := (congrArg Prod.fst hp₁).symm.trans hf₂
        rw [huj] at hj₁
        cases hj₁
    · rcases hs2 with ⟨_, hp₂, hj₂, _, _⟩ | ⟨_, _, hp₂, hj₂⟩ | ⟨hg₂, _, _, _, hc₂⟩
      · rw [hf₁] at hj₂
        have hvj : v.1 = true := (congrArg Prod.fst hp₂).symm.trans ht₁
        rw [hvj] at hj₂
        cases hj₂
      · rw [ht₁] at hj₂
        have hvj : v.1 = false := (congrArg Prod.fst hp₂).symm.trans hf₁
        rw [hvj] at hj₂
        cases hj₂
      · rcases hc₁ with ⟨hu₁, hu₂⟩ | ⟨hu₁, hu₂⟩ <;> rcases hc₂ with ⟨hv₁, hv₂⟩ | ⟨hv₁, hv₂⟩
        · exact hu₁.symm.trans hv₁
        · exact (hcross hg₁ hg₂ hf₁ ht₁ hs₁ hu₁ hv₁ hv₂ hu₂).elim
        · exact (hcross hg₂ hg₁ hf₁ ht₁ hs₁ hv₁ hu₁ hu₂ hv₂).elim
        · exact hu₁.symm.trans hv₁
  have hdisj : Disjoint (cutLower w b) (npGood w a K c) := by
    refine Finset.disjoint_left.mpr fun v hv ht => ?_
    have := hbLower hv
    have := haUpper ht
    omega
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (hshape hv).1
  · change (domain.image F).card = _
    rw [Finset.card_image_iff.mpr hinj, Finset.card_union_of_disjoint hdisj]

private theorem np_assign_contains {w : Bool → Walk} {a b : ℤ} {c : Bool}
    {p : Vertex × Vertex} (hp : p ∈ (cutLower w b ∪ npGood w a (b + 1 - a) c).image (npAssign w a b)) :
    p.1 ∈ cutUpper w a ∨ p.2 ∈ cutUpper w a ∨ p.2 ∈ cutLower w b := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
  rcases Finset.mem_union.mp hv with hlow | hgood
  · have hq : level w v ≤ b := (Finset.mem_filter.mp hlow).2
    simp [npAssign, hq, hlow]
  · have hu := (np_good_spec hgood).1
    simp only [npAssign]
    split
    · rename_i h
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, h⟩))
    · split
      · split <;> simp [hu]
      · exact Or.inl hu

private theorem np_marked_card (w : Bool → Walk) (a K : ℤ) (c : Bool) :
    (npMarked w a K c).card ≤ (K + 1 - a).toNat := by
  rw [← Int.card_Icc]
  refine Finset.card_le_card_of_injOn (level w) ?_ ?_
  · intro v hv
    obtain ⟨hu, _, hq, _⟩ := Finset.mem_filter.mp (show v ∈ npMarked w a K c from hv)
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hu).2, hq⟩
  · intro u hu v hv heq
    obtain ⟨_, huc, _, hut⟩ := Finset.mem_filter.mp (show u ∈ npMarked w a K c from hu)
    obtain ⟨_, hvc, _, hvt⟩ := Finset.mem_filter.mp (show v ∈ npMarked w a K c from hv)
    exact Prod.ext (huc.trans hvc.symm) (by rw [hut, hvt, heq])

private noncomputable def npEqual (w : Bool → Walk) (a K : ℤ) (c : Bool) : Finset Vertex :=
  ((cutUpper w a) \ npMarked w a K c).filter fun v => level w v = npThresh w a v.1

private def npExtra (a K : ℤ) (c j : Bool) (q : ℤ) : ℕ :=
  if a ≤ q ∧ q < 0 ∧ ¬(j = c ∧ q ≤ K) then 1 else 0

private theorem np_slice_card {w : Bool → Walk} {a K : ℤ} {c : Bool}
    (hw : ∀ j, WalkFacts (w j)) (j : Bool) :
    ((npEqual w a K c).filter (fun v => v.1 = j)).card ≤
      (w j).up + npExtra a K c j (npThresh w a j) := by
  classical
  let q := npThresh w a j
  let slice := (npEqual w a K c).filter (fun v => v.1 = j)
  change slice.card ≤ (w j).up + npExtra a K c j q
  have hslice {v} (hv : v ∈ slice) : v.1 = j ∧ v.2 ∈ (w j).visits q ∧ a ≤ q ∧
      (j = c ∧ q ≤ K → v.2 ≠ npHit (w j) 0 q) := by
    obtain ⟨heq, hj⟩ := Finset.mem_filter.mp hv
    obtain ⟨hrem, hq⟩ := Finset.mem_filter.mp heq
    obtain ⟨hu, hm⟩ := Finset.mem_sdiff.mp hrem
    obtain ⟨hvert, hqa⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv1, hv2⟩ := mem_vertices.mp hvert
    rw [hj] at hq hv2
    change level w v = q at hq
    rw [hq] at hqa
    have ht : (w j).height v.2 = q := by simpa only [level, hj] using hq
    refine ⟨hj, np_mem_visits.mpr ⟨hv1, hv2, ht⟩, hqa, ?_⟩
    rintro ⟨hjc, hK⟩ hfirst
    exact hm (Finset.mem_filter.mpr ⟨hu, hj.trans hjc, hq ▸ hK, by rwa [hq, ← hjc]⟩)
  have hbound (T : Finset ℕ) (hT : ∀ v ∈ slice, v.2 ∈ T) : slice.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun v hv => hT v hv) ?_
    intro u hu v hv huv
    exact Prod.ext ((hslice hu).1.trans (hslice hv).1.symm) huv
  have hvisit := hbound ((w j).visits q) (fun _ hv => (hslice hv).2.1)
  by_cases hqa : a ≤ q
  · by_cases hmark : j = c ∧ q ≤ K
    · have hsmall : slice.card ≤ (w j).up := by
        by_cases hne : ((w j).visits q).Nonempty
        · obtain ⟨t, ht⟩ := hne
          have ht0 : 0 < t := by have := (np_mem_visits.mp ht).1; omega
          have hfirst := (np_hit_spec ht ht0).1
          have herase := hbound (((w j).visits q).erase (npHit (w j) 0 q))
            (fun v hv => Finset.mem_erase.mpr ⟨(hslice hv).2.2.2 hmark, (hslice hv).2.1⟩)
          rw [Finset.card_erase_of_mem hfirst] at herase
          have := (hw j).visitsAnyUp q
          omega
        · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
          rw [hemp, Finset.card_empty] at hvisit
          omega
      omega
    · by_cases hneg : q < 0
      · simpa [npExtra, hqa, hmark, hneg] using hvisit.trans ((hw j).visitsAnyUp q)
      · have hsmall : ((w j).visits q).card ≤ (w j).up := by
          by_cases hpos : 0 < q
          · by_cases hne : ((w j).visits q).Nonempty
            · have := (hw j).visitsPos hpos hne
              omega
            · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
          · have hzero : q = 0 := by omega
            rw [hzero]
            exact (hw j).visitsZero.trans (min_le_left _ _)
        exact (hvisit.trans hsmall).trans (Nat.le_add_right _ _)
  · have hemp : slice = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hqa (hslice hv).2.2.1
    simp [hemp]

private theorem np_equal_card {w : Bool → Walk} {a K : ℤ} {c : Bool}
    (hw : ∀ j, WalkFacts (w j)) : (npEqual w a K c).card ≤ (w false).up + (w true).up +
      npExtra a K c false (npThresh w a false) + npExtra a K c true (npThresh w a true) := by
  have hfalse := np_slice_card (a := a) (K := K) (c := c) hw false
  have htrue := np_slice_card (a := a) (K := K) (c := c) hw true
  have hpart := Finset.card_filter_add_card_filter_not (s := npEqual w a K c) (fun v => v.1 = false)
  have heq : ((npEqual w a K c).filter (fun v => ¬ v.1 = false)) =
      ((npEqual w a K c).filter (fun v => v.1 = true)) := by
    ext v
    cases h : v.1 <;> simp [h]
  rw [heq] at hpart
  omega

private theorem np_upper_partition (w : Bool → Walk) (a K : ℤ) (c : Bool) :
    (cutUpper w a).card = (npGood w a K c).card + (npEqual w a K c).card +
      (npMarked w a K c).card := by
  have hrem := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset _ _ : npMarked w a K c ⊆ cutUpper w a)
  change (cutUpper w a \ npMarked w a K c).card + (npMarked w a K c).card = _ at hrem
  have hpart := Finset.card_filter_add_card_filter_not (s := cutUpper w a \ npMarked w a K c)
    (fun v => level w v = npThresh w a v.1)
  change (npEqual w a K c).card + (npGood w a K c).card = _ at hpart
  omega

private theorem np_corner {w : Bool → Walk} {c : Bool} (hw : ∀ j, WalkFacts (w j))
    (hfalse : (w false).lastHeight = -3) (htrue : (w true).lastHeight = -3)
    (himage : ((cutLower w (-5) ∪ npGood w (-1) (-3) c).image (npAssign w (-1) (-5))) ⊆
      cutShell w (-1) (-5)) :
    ((cutLower w (-5) ∪ npGood w (-1) (-3) c).image (npAssign w (-1) (-5))).card + 1 ≤
      (cutShell w (-1) (-5)).card := by
  obtain ⟨hf, hlf⟩ := np_cross_hit (j := false) (q := -2) hw (by omega) (by decide)
  obtain ⟨ht, hlt⟩ := np_cross_hit (j := true) (q := -2) hw (by omega) (by decide)
  let p : Vertex × Vertex := ((false, npHit (w false) 0 (-2)), (true, npHit (w true) 0 (-2)))
  let image := (cutLower w (-5) ∪ npGood w (-1) (-3) c).image (npAssign w (-1) (-5))
  have hlf' : level w p.1 = -2 := hlf
  have hlt' : level w p.2 = -2 := hlt
  have hmem : p ∈ cutShell w (-1) (-5) := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hf, ht⟩, Or.inr ⟨rfl, rfl, by omega⟩⟩
  have hnot : p ∉ image := by
    intro hp
    rcases np_assign_contains (a := -1) (b := -5) hp with hp | hp | hp
    · have := (Finset.mem_filter.mp hp).2
      omega
    · have := (Finset.mem_filter.mp hp).2
      omega
    · have := (Finset.mem_filter.mp hp).2
      omega
  have hsub : insert p image ⊆ cutShell w (-1) (-5) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with h | h
    · exact h ▸ hmem
    · exact himage h
  simpa only [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub

set_option maxHeartbeats 600000 in
private theorem cutBound_nonpositive (w : Bool → Walk) (P r : ℕ) (a b : ℤ)
    (ha : a = (P : ℤ) - r) (hgap : 4 ≤ a - b)
    (hP : P = (w false).up + (w true).up)
    (he : (w false).lastHeight + (w true).lastHeight = a + b)
    (hw : ∀ j, WalkFacts (w j)) (h0 : a ≤ 0) :
    (cutUpper w a).card + (cutLower w b).card ≤ (cutShell w a b).card + r := by
  let K := b + 1 - a
  let c := if 0 < npThresh w a false then true else false
  let E (j : Bool) := npExtra a K c j (npThresh w a j)
  have hsum : npThresh w a false + npThresh w a true = K + 1 := by
    have hs := np_thresh_sum he false
    change npThresh w a false + npThresh w a true = b + 2 - a at hs
    dsimp [K]
    omega
  have hK : K ≤ -3 := by dsimp [K]; omega
  have hc : ∀ j, 0 < npThresh w a (!j) → j = c := by
    intro j hj
    cases j
    · have hpos : 0 < npThresh w a true := hj
      have hnon : ¬ 0 < npThresh w a false := by omega
      simp [c, hnon]
    · have hpos : 0 < npThresh w a false := hj
      simp [c, hpos]
  obtain ⟨hsub, himage⟩ := np_assign_image hw h0 hgap he hc
  have hgood : (cutLower w b).card + (npGood w a K c).card ≤ (cutShell w a b).card := by
    rw [← himage]
    exact Finset.card_le_card hsub
  have hpart := np_upper_partition w a K c
  have hmarked : (npMarked w a K c).card ≤ (-2 - a).toNat :=
    (np_marked_card w a K c).trans (by omega)
  have heq : (npEqual w a K c).card ≤ P + E false + E true := by
    rw [hP]
    exact np_equal_card hw
  have hE (j : Bool) : E j ≤ 1 := by
    dsimp [E, npExtra]
    split <;> omega
  have hEneg {j : Bool} (h : E j = 1) : a ≤ npThresh w a j ∧ npThresh w a j < 0 := by
    dsimp [E, npExtra] at h
    split at h
    · rename_i hh
      exact ⟨hh.1, hh.2.1⟩
    · omega
  by_cases hf : 0 < npThresh w a false
  · have hc' : c = true := by simp [c, hf]
    have ht : npThresh w a true ≤ K := by omega
    have hEf : E false = 0 := by simp [E, npExtra, not_lt.mpr hf.le]
    have hEt : E true = 0 := by simp [E, npExtra, hc', ht]
    omega
  by_cases ht : 0 < npThresh w a true
  · have hc' : c = false := by simp [c, hf]
    have hsf : npThresh w a false ≤ K := by omega
    have hEf : E false = 0 := by simp [E, npExtra, hc', hsf]
    have hEt : E true = 0 := by simp [E, npExtra, not_lt.mpr ht.le]
    omega
  by_cases ha2 : a ≤ -2
  · have := hE false
    have := hE true
    omega
  by_cases ha0 : a = 0
  · have hEf : E false = 0 := by by_contra! h; have := hEneg (show E false = 1 by have := hE false; omega); omega
    have hEt : E true = 0 := by by_contra! h; have := hEneg (show E true = 1 by have := hE true; omega); omega
    omega
  have ha1 : a = -1 := by omega
  by_cases hEf : E false = 1
  · by_cases hEt : E true = 1
    · obtain ⟨hsf₁, hsf₂⟩ := hEneg hEf
      obtain ⟨hst₁, hst₂⟩ := hEneg hEt
      have hs0 : (w false).lastHeight = -3 := by dsimp [npThresh] at hsf₁ hsf₂; omega
      have hs1 : (w true).lastHeight = -3 := by dsimp [npThresh] at hst₁ hst₂; omega
      have hb : b = -5 := by omega
      have hplus : (cutLower w b).card + (npGood w a K c).card + 1 ≤ (cutShell w a b).card := by
        rw [← himage]
        rw [ha1, hb] at hsub ⊢
        exact np_corner (c := c) hw hs0 hs1 hsub
      omega
    · have := hE true
      omega
  · have := hE false
    have := hE true
    omega

end HammingThree

namespace HammingThree

open Finset

/-- A cut in the shortened walk, expressed as a cut in the original walk. -/
private def deleteTwoCut (a t : ℕ) : ℕ := if t ≤ a then t else t + 2

private theorem deleteTwoCut_strictMono (a : ℕ) : StrictMono (deleteTwoCut a) := by
  intro s t hst
  unfold deleteTwoCut
  split_ifs <;> omega

private def deleteTwoEmbedding (a : ℕ) : ℕ ↪ ℕ :=
  ⟨deleteTwoCut a, (deleteTwoCut_strictMono a).injective⟩

private def deleteTwoWalk (a : ℕ) (w : ℕ → ℤ) : ℕ → ℤ := fun t => w (deleteTwoCut a t)

private abbrev deletedCut (a t : ℕ) : Prop := t = a + 1 ∨ t = a + 2

private abbrev pairTouchesDeletedCuts (a : ℕ) (p : ℕ × ℕ) : Prop :=
  deletedCut a p.1 ∨ deletedCut a p.2

private abbrev tripleTouchesDeletedCuts (a : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  deletedCut a p.1 ∨ deletedCut a p.2.1 ∨ deletedCut a p.2.2

@[simp] theorem deleteTwoEmbedding_zero (a : ℕ) : deleteTwoEmbedding a 0 = 0 := by
  simp [deleteTwoEmbedding, deleteTwoCut]

@[simp] theorem deleteTwoEmbedding_lt_iff (a s t : ℕ) :
    deleteTwoEmbedding a s < deleteTwoEmbedding a t ↔ s < t :=
  (deleteTwoCut_strictMono a).lt_iff_lt

@[simp] theorem deleteTwoEmbedding_pos_iff (a t : ℕ) :
    0 < deleteTwoEmbedding a t ↔ 0 < t := by
  simpa only [deleteTwoEmbedding_zero] using deleteTwoEmbedding_lt_iff a 0 t

private theorem deleteTwoEmbedding_lt_bound_iff {N a t : ℕ} (ha : a + 2 < N) :
    deleteTwoEmbedding a t < N ↔ t < N - 2 := by
  change deleteTwoCut a t < N ↔ t < N - 2
  unfold deleteTwoCut
  split_ifs <;> omega

@[simp] theorem deleteTwoEmbedding_avoids (a t : ℕ) :
    ¬ deletedCut a (deleteTwoEmbedding a t) := by
  change ¬ deletedCut a (deleteTwoCut a t)
  unfold deleteTwoCut
  split_ifs <;> omega

private theorem exists_deleteTwoEmbedding_iff (a c : ℕ) :
    (∃ t, deleteTwoEmbedding a t = c) ↔ ¬ deletedCut a c := by
  constructor
  · rintro ⟨t, rfl⟩
    exact deleteTwoEmbedding_avoids a t
  · intro hc
    by_cases hca : c ≤ a
    · exact ⟨c, if_pos hca⟩
    · have h : ¬ c - 2 ≤ a := by omega
      refine ⟨c - 2, ?_⟩
      change deleteTwoCut a (c - 2) = c
      rw [deleteTwoCut, if_neg h]
      omega

@[simp] theorem deleteTwoWalk_apply (a : ℕ) (w : ℕ → ℤ) (t : ℕ) :
    deleteTwoWalk a w t = w (deleteTwoEmbedding a t) := rfl

private theorem deleteTwoThresholds {N r h a : ℕ} (ha : a + 2 < N)
    (hr : 0 < r) (hh : 0 < h) :
    ((h - 1 : ℕ) : ℤ) - ((r - 1 : ℕ) : ℤ) = (h : ℤ) - r ∧
    ((h - 1 : ℕ) : ℤ) + ((r - 1 : ℕ) : ℤ) - ((N - 2 : ℕ) : ℤ) =
      (h : ℤ) + r - N := by
  constructor <;> omega

private theorem lowPairs_deleteTwo_mem_iff {N r h a : ℕ} (w : ℕ → ℤ)
    (ha : a + 2 < N) (hr : 0 < r) (hh : 0 < h) (p : ℕ × ℕ) :
    ((deleteTwoEmbedding a).prodMap (deleteTwoEmbedding a)) p ∈ lowPairs N r h w ↔
      p ∈ lowPairs (N - 2) (r - 1) (h - 1) (deleteTwoWalk a w) := by
  have ⟨h₁, h₂⟩ := deleteTwoThresholds ha hr hh
  simp only [lowPairs, mem_filter, mem_product, mem_range, Function.Embedding.coe_prodMap,
    Prod.map_fst, Prod.map_snd, deleteTwoEmbedding_lt_bound_iff ha,
    deleteTwoEmbedding_lt_iff, deleteTwoWalk_apply, h₁, h₂]

private theorem shellTriples_deleteTwo_mem_iff {N r h a : ℕ} (w : ℕ → ℤ)
    (ha : a + 2 < N) (hr : 0 < r) (hh : 0 < h) (p : ℕ × ℕ × ℕ) :
    ((deleteTwoEmbedding a).prodMap ((deleteTwoEmbedding a).prodMap (deleteTwoEmbedding a))) p ∈
      shellTriples N r h w ↔
      p ∈ shellTriples (N - 2) (r - 1) (h - 1) (deleteTwoWalk a w) := by
  have ⟨h₁, _⟩ := deleteTwoThresholds ha hr hh
  simp only [shellTriples, mem_filter, mem_product, mem_range, Function.Embedding.coe_prodMap,
    Prod.map_fst, Prod.map_snd, deleteTwoEmbedding_lt_bound_iff ha,
    deleteTwoEmbedding_pos_iff, deleteTwoEmbedding_lt_iff, deleteTwoWalk_apply, h₁]

private theorem lowPairs_deleteTwo_map {N r h a : ℕ} (w : ℕ → ℤ)
    (ha : a + 2 < N) (hr : 0 < r) (hh : 0 < h) :
    (lowPairs (N - 2) (r - 1) (h - 1) (deleteTwoWalk a w)).map
        ((deleteTwoEmbedding a).prodMap (deleteTwoEmbedding a)) =
      (lowPairs N r h w).filter (fun p => ¬ pairTouchesDeletedCuts a p) := by
  ext p
  rw [mem_map, mem_filter]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(lowPairs_deleteTwo_mem_iff w ha hr hh q).2 hq, ?_⟩
    exact not_or_intro (deleteTwoEmbedding_avoids a q.1) (deleteTwoEmbedding_avoids a q.2)
  · rintro ⟨hp, hkeep⟩
    have ⟨hkeep₁, hkeep₂⟩ := not_or.mp hkeep
    obtain ⟨x, hx⟩ := (exists_deleteTwoEmbedding_iff a p.1).2 hkeep₁
    obtain ⟨y, hy⟩ := (exists_deleteTwoEmbedding_iff a p.2).2 hkeep₂
    have heq : ((deleteTwoEmbedding a).prodMap (deleteTwoEmbedding a)) (x, y) = p :=
      Prod.ext hx hy
    exact ⟨(x, y), (lowPairs_deleteTwo_mem_iff w ha hr hh (x, y)).1 (heq ▸ hp), heq⟩

private theorem shellTriples_deleteTwo_map {N r h a : ℕ} (w : ℕ → ℤ)
    (ha : a + 2 < N) (hr : 0 < r) (hh : 0 < h) :
    (shellTriples (N - 2) (r - 1) (h - 1) (deleteTwoWalk a w)).map
        ((deleteTwoEmbedding a).prodMap ((deleteTwoEmbedding a).prodMap (deleteTwoEmbedding a))) =
      (shellTriples N r h w).filter (fun p => ¬ tripleTouchesDeletedCuts a p) := by
  ext p
  rw [mem_map, mem_filter]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(shellTriples_deleteTwo_mem_iff w ha hr hh q).2 hq, ?_⟩
    exact not_or_intro (deleteTwoEmbedding_avoids a q.1) <|
      not_or_intro (deleteTwoEmbedding_avoids a q.2.1) (deleteTwoEmbedding_avoids a q.2.2)
  · rintro ⟨hp, hkeep⟩
    have ⟨hkeep₁, hkeep₂₃⟩ := not_or.mp hkeep
    have ⟨hkeep₂, hkeep₃⟩ := not_or.mp hkeep₂₃
    obtain ⟨x, hx⟩ := (exists_deleteTwoEmbedding_iff a p.1).2 hkeep₁
    obtain ⟨y, hy⟩ := (exists_deleteTwoEmbedding_iff a p.2.1).2 hkeep₂
    obtain ⟨z, hz⟩ := (exists_deleteTwoEmbedding_iff a p.2.2).2 hkeep₃
    have heq : ((deleteTwoEmbedding a).prodMap
        ((deleteTwoEmbedding a).prodMap (deleteTwoEmbedding a))) (x, y, z) = p :=
      Prod.ext hx (Prod.ext hy hz)
    exact ⟨(x, y, z), (shellTriples_deleteTwo_mem_iff w ha hr hh (x, y, z)).1 (heq ▸ hp), heq⟩

private theorem lowPairs_deleteTwo_card {N r h a : ℕ} (w : ℕ → ℤ)
    (ha : a + 2 < N) (hr : 0 < r) (hh : 0 < h) :
    (lowPairs (N - 2) (r - 1) (h - 1) (deleteTwoWalk a w)).card =
      ((lowPairs N r h w).filter (fun p => ¬ pairTouchesDeletedCuts a p)).card := by
  rw [← lowPairs_deleteTwo_map w ha hr hh, card_map]

private theorem shellTriples_deleteTwo_card {N r h a : ℕ} (w : ℕ → ℤ)
    (ha : a + 2 < N) (hr : 0 < r) (hh : 0 < h) :
    (shellTriples (N - 2) (r - 1) (h - 1) (deleteTwoWalk a w)).card =
      ((shellTriples N r h w).filter (fun p => ¬ tripleTouchesDeletedCuts a p)).card := by
  rw [← shellTriples_deleteTwo_map w ha hr hh, card_map]

private theorem lowPairs_deleteTwo_card_add {N r h a : ℕ} (w : ℕ → ℤ)
    (ha : a + 2 < N) (hr : 0 < r) (hh : 0 < h) :
    (lowPairs (N - 2) (r - 1) (h - 1) (deleteTwoWalk a w)).card +
      ((lowPairs N r h w).filter (pairTouchesDeletedCuts a)).card = (lowPairs N r h w).card := by
  rw [lowPairs_deleteTwo_card w ha hr hh, Nat.add_comm]
  exact card_filter_add_card_filter_not (pairTouchesDeletedCuts a)

private theorem shellTriples_deleteTwo_card_add {N r h a : ℕ} (w : ℕ → ℤ)
    (ha : a + 2 < N) (hr : 0 < r) (hh : 0 < h) :
    (shellTriples (N - 2) (r - 1) (h - 1) (deleteTwoWalk a w)).card +
      ((shellTriples N r h w).filter (tripleTouchesDeletedCuts a)).card = (shellTriples N r h w).card := by
  rw [shellTriples_deleteTwo_card w ha hr hh, Nat.add_comm]
  exact card_filter_add_card_filter_not (tripleTouchesDeletedCuts a)

end HammingThree

namespace HammingThree

private def CutBoundAt : Prop :=
  ∀ {w : ℕ → ℤ} {N r h t o : ℕ}, 2*r+4 ≤ N → 0 < t → t < N →
    w 0 = 0 → (∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1) →
    o ≤ 1 → 2*o ≤ t → o ≤ r → w N = 2*(h : ℤ)-N → w (t-2*o) = w t →
    (lowAt N r h w t o).card ≤ (shellAt N r h w t o).card + (r-o+1)

private theorem lowAt_split {N r h a : ℕ} (w : ℕ → ℤ) :
    ((lowPairs N r h w).filter (pairTouchesDeletedCuts a)).card =
      (lowAt N r h w (a+1) 0).card + (lowAt N r h w (a+2) 1).card := by
  have hs : (lowPairs N r h w).filter (pairTouchesDeletedCuts a) =
      lowAt N r h w (a+1) 0 ∪ lowAt N r h w (a+2) 1 := by
    ext p
    simp only [mem_filter, mem_union, lowAt, pairTouchesDeletedCuts, deletedCut, cutAllowed,
      eq_self, Nat.one_ne_zero, true_or, false_or, and_true]
    have he : a+2-1 = a+1 := by omega
    rw [he]
    tauto
  rw [hs, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro p hp hq
  simp only [mem_filter, lowAt, cutAllowed, Nat.one_ne_zero, false_or] at hp hq
  have he : a+2-1 = a+1 := by omega
  rw [he] at hq
  tauto

private theorem shellAt_split {N r h a : ℕ} (w : ℕ → ℤ) :
    ((shellTriples N r h w).filter (tripleTouchesDeletedCuts a)).card =
      (shellAt N r h w (a+1) 0).card + (shellAt N r h w (a+2) 1).card := by
  have hs : (shellTriples N r h w).filter (tripleTouchesDeletedCuts a) =
      shellAt N r h w (a+1) 0 ∪ shellAt N r h w (a+2) 1 := by
    ext p
    simp only [mem_filter, mem_union, shellAt, tripleTouchesDeletedCuts, deletedCut, cutAllowed,
      eq_self, Nat.one_ne_zero, true_or, false_or, and_true]
    have he : a+2-1 = a+1 := by omega
    rw [he]
    tauto
  rw [hs, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro p hp hq
  simp only [mem_filter, shellAt, cutAllowed, Nat.one_ne_zero, false_or] at hp hq
  have he : a+2-1 = a+1 := by omega
  rw [he] at hq
  tauto

private theorem deleteTwo_step {w : ℕ → ℤ} {N a : ℕ}
    (ha : a+2 < N) (hreturn : w (a+2) = w a)
    (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1) :
    ∀ i < N-2, deleteTwoWalk a w (i+1) = deleteTwoWalk a w i + 1 ∨
      deleteTwoWalk a w (i+1) = deleteTwoWalk a w i - 1 := by
  intro i hi
  rcases lt_trichotomy i a with h | h | h
  · have hi' : i+1 ≤ a := by omega
    simpa [deleteTwoWalk, deleteTwoCut, hi', h.le] using hstep i (by omega)
  · subst i
    have h := hstep (a+2) ha
    simpa [deleteTwoWalk, deleteTwoCut, Nat.not_succ_le_self, hreturn, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h
  · have hi' : ¬ i+1 ≤ a := by omega
    simpa [deleteTwoWalk, deleteTwoCut, hi', not_le.mpr h, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using hstep (i+2) (by omega)

private theorem deleteTwo_count_step (hbound : CutBoundAt) {w : ℕ → ℤ} {N r h a : ℕ}
    (hn : 2*r+4 ≤ N) (ha : a+2 < N) (hr : 0 < r) (hh : 0 < h)
    (hzero : w 0 = 0) (hend : w N = 2*(h : ℤ)-N)
    (hreturn : w (a+2) = w a)
    (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1)
    (hprev : (lowPairs (N-2) (r-1) (h-1) (deleteTwoWalk a w)).card +
      constantCount (N-2) (r-1) (h-1) ≤
        (shellTriples (N-2) (r-1) (h-1) (deleteTwoWalk a w)).card + (r-1+1)^2) :
    (lowPairs N r h w).card + constantCount N r h ≤
      (shellTriples N r h w).card + (r+1)^2 := by
  have hfirst := hbound (w := w) (N := N) (r := r) (h := h) (t := a+1) (o := 0)
    hn (by omega) (by omega) hzero hstep (by omega) (by omega) (by omega) hend (by simp)
  have hsecond := hbound (w := w) (N := N) (r := r) (h := h) (t := a+2) (o := 1)
    hn (by omega) ha hzero hstep (by omega) (by omega) hr hend (by simpa using hreturn.symm)
  have hlow := lowPairs_deleteTwo_card_add w ha hr hh
  have hshell := shellTriples_deleteTwo_card_add w ha hr hh
  rw [lowAt_split] at hlow
  rw [shellAt_split] at hshell
  have hc : constantCount (N-2) (r-1) (h-1) = constantCount N r h := by
    unfold constantCount
    have he : h-1 ≤ r-1 ∨ N-2 ≤ h-1+(r-1) ↔ h ≤ r ∨ N ≤ h+r := by omega
    simp only [he]
  rw [hc] at hprev
  have hs : (r+1)^2 = (r-1+1)^2 + 2*r+1 := by
    rw [Nat.sub_add_cancel hr]
    ring
  omega

end HammingThree

namespace HammingThree

private theorem cutBoundAt_holds : CutBoundAt := by
  intro w N r h t o hn ht0 ht hzero hstep ho hot hor hend hreturn
  let W := cutWalks w N t o ht hzero hstep ho hot
  let a := (h : ℤ) - r - w t
  let b := (h : ℤ) + r - N - w t
  let P := (W false).up + (W true).up
  let Q := (W false).down + (W true).down
  have hbal := cutWalks_balance ht hzero hstep ho hot hend hreturn
  change (P : ℤ) = (h : ℤ)-w t-o ∧ (Q : ℤ) = (N : ℤ)-h+w t-o at hbal
  have ha : a = (P : ℤ) - (r-o : ℕ) := by dsimp [a]; omega
  have hb : b = ((r-o : ℕ) : ℤ) - Q := by dsimp [b]; omega
  have hgap : 4 ≤ a-b := by dsimp [a,b]; omega
  have he : (W false).lastHeight + (W true).lastHeight = a+b := by
    change -w (t-2*o) + (w N-w (N-(N-t))) = a+b
    have ht' : N-(N-t) = t := by omega
    rw [hreturn, ht', hend]
    dsimp [a,b]
    ring
  have hw (j : Bool) := (W j).facts
  have hlow := lowAt_card_le (r := r) ht0 ht hzero hstep ho hot hend
  have hshell := shellAt_card_ge (r := r) ht0 ht hzero hstep ho hot hend
  change (lowAt N r h w t o).card ≤ (cutLowVertices W a b).card at hlow
  change (cutShell W a b).card ≤ (shellAt N r h w t o).card at hshell
  have hc := cutLowVertices_card W a b
  by_cases hp : 2 ≤ a
  · have hbnd := cutBound_positive W Q (r-o) a b hb hgap rfl he hw hp
    by_cases hroot : a ≤ 0 ∨ 0 ≤ b
    · rw [if_pos hroot] at hc hbnd
      omega
    · rw [if_neg hroot] at hc hbnd
      omega
  by_cases h1 : a = 1
  · have hb' : b ≤ -3 := by omega
    have he' := he
    rw [h1] at he'
    have hbnd := cutBound_one W b hb' he' hw
    have hroot : ¬ (a ≤ 0 ∨ 0 ≤ b) := by omega
    rw [if_neg hroot, h1] at hc
    change (cutUpper W 1).card + (cutLower W b).card ≤ (cutShell W 1 b).card + P at hbnd
    rw [h1] at hlow hshell
    omega
  · have h0 : a ≤ 0 := by omega
    have hbnd := cutBound_nonpositive W P (r-o) a b ha hgap rfl he hw h0
    rw [if_pos (Or.inl h0)] at hc
    omega

end HammingThree

namespace HammingThree

open Finset

private def reverseSignedPrefix (N : ℕ) (w : ℕ → ℤ) (t : ℕ) : ℤ :=
  w (N - t) - w N

private theorem reverseSignedPrefix_start (N : ℕ) (w : ℕ → ℤ) :
    reverseSignedPrefix N w 0 = 0 := by
  simp [reverseSignedPrefix]

private theorem reverseSignedPrefix_endpoint {N h : ℕ} {w : ℕ → ℤ} (hh : h ≤ N)
    (hstart : w 0 = 0) (hend : w N = 2 * (h : ℤ) - N) :
    reverseSignedPrefix N w N = 2 * ((N - h : ℕ) : ℤ) - N := by
  simp only [reverseSignedPrefix, Nat.sub_self, hstart, Nat.cast_sub hh]
  omega

private theorem reverseSignedPrefix_step {N : ℕ} {w : ℕ → ℤ}
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1) :
    ∀ i < N, reverseSignedPrefix N w (i + 1) = reverseSignedPrefix N w i + 1 ∨
      reverseSignedPrefix N w (i + 1) = reverseSignedPrefix N w i - 1 := by
  intro i hi
  have hindex : N - (i + 1) + 1 = N - i := by omega
  have hs := hstep (N - (i + 1)) (by omega)
  rw [hindex] at hs
  unfold reverseSignedPrefix
  omega

private theorem constantCount_reverse {N r h : ℕ} (hh : h ≤ N) :
    constantCount N r (N - h) = constantCount N r h := by
  have he : (N - h ≤ r ∨ N ≤ N - h + r) ↔ (h ≤ r ∨ N ≤ h + r) := by omega
  simp only [constantCount, he]

private theorem reverse_mem_lowPairs {N r h a b : ℕ} {w : ℕ → ℤ} :
    (a, b) ∈ lowPairs N r h w ↔ a < b ∧ b < N ∧
      ((h : ℤ) - r ≤ w b - w a ∨ w b - w a ≤ (h : ℤ) + r - N) := by
  simp only [lowPairs, mem_filter, mem_product, mem_range]
  omega

private def reversePair (N : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ :=
  if ab.1 = 0 then (0, N - ab.2) else (N - ab.2, N - ab.1)

private theorem reversePair_order {N a b : ℕ} (hab : a < b) (hb : b < N) :
    (reversePair N (a, b)).1 < (reversePair N (a, b)).2 ∧
      (reversePair N (a, b)).2 < N := by
  by_cases ha : a = 0 <;> simp [reversePair, ha] <;> omega

private theorem reversePair_twice {N a b : ℕ} (hab : a < b) (hb : b < N) :
    reversePair N (reversePair N (a, b)) = (a, b) := by
  have hb' : N - b ≠ 0 := by omega
  have hbb : N - (N - b) = b := by omega
  have haa : N - (N - a) = a := by omega
  by_cases ha : a = 0 <;> simp [reversePair, ha, hb', hbb, haa]

private theorem reversePair_mem {N r h a b : ℕ} {w : ℕ → ℤ} (hh : h ≤ N)
    (hstart : w 0 = 0) (hend : w N = 2 * (h : ℤ) - N) (hab : a < b) (hb : b < N) :
    reversePair N (a, b) ∈ lowPairs N r (N - h) (reverseSignedPrefix N w) ↔
      (a, b) ∈ lowPairs N r h w := by
  have hbb : N - (N - b) = b := by omega
  have haa : N - (N - a) = a := by omega
  by_cases ha : a = 0
  · subst a
    simp only [reversePair, if_true, reverse_mem_lowPairs, reverseSignedPrefix, hbb,
      Nat.sub_zero, hstart, Nat.cast_sub hh]
    omega
  · simp only [reversePair, ha, if_false, reverse_mem_lowPairs, reverseSignedPrefix,
      hbb, haa, Nat.cast_sub hh]
    omega

private theorem lowPairs_reverse_card {N r h : ℕ} {w : ℕ → ℤ} (hh : h ≤ N)
    (hstart : w 0 = 0) (hend : w N = 2 * (h : ℤ) - N) :
    (lowPairs N r (N - h) (reverseSignedPrefix N w)).card = (lowPairs N r h w).card := by
  symm
  refine Finset.card_nbij' (reversePair N) (reversePair N) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, hb, _⟩ := reverse_mem_lowPairs.mp hp
    exact (reversePair_mem hh hstart hend hab hb).mpr hp
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, hb, _⟩ := reverse_mem_lowPairs.mp hp
    obtain ⟨hab', hb'⟩ := reversePair_order hab hb
    exact (reversePair_mem hh hstart hend hab' hb').mp (by rwa [reversePair_twice hab hb])
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, hb, _⟩ := reverse_mem_lowPairs.mp hp
    exact reversePair_twice hab hb
  · rintro ⟨a, b⟩ hp
    obtain ⟨hab, hb, _⟩ := reverse_mem_lowPairs.mp hp
    exact reversePair_twice hab hb

private theorem reverse_mem_shellTriples {N r h a b c : ℕ} {w : ℕ → ℤ} :
    (a, b, c) ∈ shellTriples N r h w ↔ 0 < a ∧ a < b ∧ b < c ∧ c < N ∧
      w a + w c - w b = (h : ℤ) - r - 1 := by
  simp only [shellTriples, mem_filter, mem_product, mem_range]
  omega

private def reverseTriple (N : ℕ) (abc : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (N - abc.2.2, N - abc.2.1, N - abc.1)

private theorem reverseTriple_twice {N a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < N) :
    reverseTriple N (reverseTriple N (a, b, c)) = (a, b, c) := by
  simp only [reverseTriple, Prod.mk.injEq]
  omega

private theorem reverseTriple_mem {N r h a b c : ℕ} {w : ℕ → ℤ} (hh : h ≤ N)
    (hend : w N = 2 * (h : ℤ) - N) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < N) :
    reverseTriple N (a, b, c) ∈ shellTriples N r (N - h) (reverseSignedPrefix N w) ↔
      (a, b, c) ∈ shellTriples N r h w := by
  have haa : N - (N - a) = a := by omega
  have hbb : N - (N - b) = b := by omega
  have hcc : N - (N - c) = c := by omega
  simp only [reverseTriple, reverse_mem_shellTriples, reverseSignedPrefix, haa, hbb, hcc,
    Nat.cast_sub hh]
  omega

private theorem shellTriples_reverse_card {N r h : ℕ} {w : ℕ → ℤ} (hh : h ≤ N)
    (hend : w N = 2 * (h : ℤ) - N) :
    (shellTriples N r (N - h) (reverseSignedPrefix N w)).card = (shellTriples N r h w).card := by
  symm
  refine Finset.card_nbij' (reverseTriple N) (reverseTriple N) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hp
    obtain ⟨ha, hab, hbc, hc, _⟩ := reverse_mem_shellTriples.mp hp
    exact (reverseTriple_mem hh hend ha hab hbc hc).mpr hp
  · rintro ⟨a, b, c⟩ hp
    obtain ⟨ha, hab, hbc, hc, _⟩ := reverse_mem_shellTriples.mp hp
    have hm := reverseTriple_mem (a := N - c) (b := N - b) (c := N - a) hh hend
      (by omega) (by omega) (by omega) (by omega) (r := r)
    change reverseTriple N (reverseTriple N (a, b, c)) ∈
      shellTriples N r (N - h) (reverseSignedPrefix N w) ↔ _ at hm
    exact hm.mp (by rwa [reverseTriple_twice hab hbc hc])
  · rintro ⟨a, b, c⟩ hp
    obtain ⟨_, hab, hbc, hc, _⟩ := reverse_mem_shellTriples.mp hp
    exact reverseTriple_twice hab hbc hc
  · rintro ⟨a, b, c⟩ hp
    obtain ⟨_, hab, hbc, hc, _⟩ := reverse_mem_shellTriples.mp hp
    exact reverseTriple_twice hab hbc hc

private theorem reverse_interval_bounds {N : ℕ} {w : ℕ → ℤ}
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    -((b : ℤ) - a) ≤ w b - w a ∧ w b - w a ≤ (b : ℤ) - a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    have hs := hstep b (by omega)
    omega

-- A positive extremal interval contains every positive step and no negative step.
private theorem reverse_base_upper {N h a b : ℕ} {w : ℕ → ℤ}
    (hstart : w 0 = 0) (hend : w N = 2 * (h : ℤ) - N)
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1)
    (hab : a < b) (hb : b < N) (hupper : (h : ℤ) ≤ w b - w a) :
    b = a + h ∧ ∀ i < N, w (i + 1) - w i = if a ≤ i ∧ i < b then 1 else -1 := by
  have bounds {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) := reverse_interval_bounds hstep hij hj
  obtain ⟨hl, _⟩ := bounds (Nat.zero_le a) (show a ≤ N by omega)
  obtain ⟨_, hu⟩ := bounds hab.le hb.le
  obtain ⟨hr, _⟩ := bounds hb.le (le_refl N)
  have hlength : b = a + h := by omega
  have hleft : w a - w 0 = -(a : ℤ) := by omega
  have hmid : w b - w a = (b : ℤ) - a := by omega
  have hright : w N - w b = -((N : ℤ) - b) := by omega
  refine ⟨hlength, fun i hi => ?_⟩
  by_cases hia : a ≤ i
  · by_cases hib : i < b
    · rw [if_pos ⟨hia, hib⟩]
      have h₁ := (bounds hia (show i ≤ N by omega)).2
      have h₂ := (bounds (show i + 1 ≤ b by omega) hb.le).2
      have hs := hstep i hi
      omega
    · rw [if_neg (fun h => hib h.2)]
      have h₁ := (bounds (show b ≤ i by omega) (show i ≤ N by omega)).1
      have h₂ := (bounds (show i + 1 ≤ N by omega) (le_refl N)).1
      have hs := hstep i hi
      omega
  · rw [if_neg (fun h => hia h.1)]
    have h₁ := (bounds (Nat.zero_le i) (show i ≤ N by omega)).1
    have h₂ := (bounds (show i + 1 ≤ a by omega) (show a ≤ N by omega)).1
    have hs := hstep i hi
    omega

private theorem reverse_base_pair {N h a b : ℕ} {w : ℕ → ℤ} (hh : h ≤ N)
    (hstart : w 0 = 0) (hend : w N = 2 * (h : ℤ) - N)
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1)
    (hp : (a, b) ∈ lowPairs N 0 h w) :
    a < b ∧ b < N ∧ (∃ s : ℤ, (s = 1 ∧ b = a + h ∨ s = -1 ∧ b = a + (N - h)) ∧
      ∀ i < N, w (i + 1) - w i = if a ≤ i ∧ i < b then s else -s) := by
  obtain ⟨hab, hb, hupper | hlower⟩ := reverse_mem_lowPairs.mp hp
  · obtain ⟨hlen, hs⟩ := reverse_base_upper hstart hend hstep hab hb (by simpa using hupper)
    refine ⟨hab, hb, 1, Or.inl ⟨rfl, hlen⟩, ?_⟩
    intro i hi
    exact hs i hi
  · have hstart' : -w 0 = 0 := by simp [hstart]
    have hend' : -w N = 2 * ((N - h : ℕ) : ℤ) - N := by
      rw [Nat.cast_sub hh]
      omega
    have hstep' (i : ℕ) (hi : i < N) :
        -w (i + 1) = -w i + 1 ∨ -w (i + 1) = -w i - 1 := by
      have hs := hstep i hi
      omega
    have hlower' : ((N - h : ℕ) : ℤ) ≤ -w b - (-w a) := by
      rw [Nat.cast_sub hh]
      omega
    obtain ⟨hlen, hs⟩ := reverse_base_upper (w := fun i => -w i) hstart' hend' hstep'
      hab hb hlower'
    refine ⟨hab, hb, -1, Or.inr ⟨rfl, hlen⟩, ?_⟩
    intro i hi
    have he : -w (i + 1) - (-w i) = if a ≤ i ∧ i < b then 1 else -1 := hs i hi
    by_cases hin : a ≤ i ∧ i < b
    · rw [if_pos hin] at he ⊢
      omega
    · rw [if_neg hin] at he ⊢
      omega

private theorem lowPairs_zero_bound {N h : ℕ} {w : ℕ → ℤ} (hh : h ≤ N)
    (hstart : w 0 = 0) (hend : w N = 2 * (h : ℤ) - N)
    (hstep : ∀ i < N, w (i + 1) = w i + 1 ∨ w (i + 1) = w i - 1) :
    (lowPairs N 0 h w).card + constantCount N 0 h ≤ 1 := by
  by_cases hc : h = 0 ∨ N ≤ h
  · have hempty : lowPairs N 0 h w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a, b⟩ hp
      obtain ⟨hab, hb, s, hs, _⟩ := reverse_base_pair hh hstart hend hstep hp
      rcases hs with ⟨_, hs⟩ | ⟨_, hs⟩ <;> omega
    simp [hempty, constantCount, hc]
  · have hone : (lowPairs N 0 h w).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq
      obtain ⟨hab, hb, s, hs, hps⟩ := reverse_base_pair hh hstart hend hstep hp
      obtain ⟨hcd, hd, t, ht, hqt⟩ := reverse_base_pair hh hstart hend hstep hq
      have hlast : N - 1 < N := by omega
      have hslast := hps (N - 1) hlast
      have htlast := hqt (N - 1) hlast
      rw [if_neg (by omega : ¬ (a ≤ N - 1 ∧ N - 1 < b))] at hslast
      rw [if_neg (by omega : ¬ (c ≤ N - 1 ∧ N - 1 < d))] at htlast
      have hst : s = t := by omega
      subst t
      have hleft : a = c := by
        have ha := hps a (by omega)
        have hac := hqt a (by omega)
        have hc' := hqt c (by omega)
        have hca := hps c (by omega)
        rw [if_pos ⟨le_rfl, hab⟩] at ha
        rw [if_pos ⟨le_rfl, hcd⟩] at hc'
        split at hac <;> split at hca <;> omega
      have hright : b = d := by omega
      exact Prod.ext hleft hright
    simpa [constantCount, hc] using hone

end HammingThree

namespace HammingThree

open Finset

private theorem constant_low_bound {N r h : ℕ} {w : ℕ → ℤ}
    (hN : 2 * r + 4 ≤ N)
    (hwidth : ∀ {a b : ℕ}, (a, b) ∈ lowPairs N r h w → b - a ≤ r ∨ N - r ≤ b - a) :
    (lowPairs N r h w).card ≤ r * N := by
  let code (ab : ℕ × ℕ) : ℕ × ℕ :=
    if ab.2 - ab.1 ≤ r then (ab.2 - ab.1, ab.1) else (N - (ab.2 - ab.1), ab.2)
  have bounds {a b : ℕ} (hab : (a, b) ∈ lowPairs N r h w) : a < b ∧ b < N := by
    have hp := Finset.mem_filter.mp hab
    exact ⟨hp.2.1, mem_range.mp (mem_product.mp hp.1).2⟩
  let endpoints (sa : ℕ × ℕ) : ℕ × ℕ :=
    if sa.2 + sa.1 < N then (sa.2, sa.2 + sa.1) else (sa.2 + sa.1 - N, sa.2)
  have roundTrip {a b : ℕ} (hab : (a, b) ∈ lowPairs N r h w) :
      endpoints (code (a, b)) = (a, b) := by
    obtain ⟨hab', hb⟩ := bounds hab
    by_cases hs : b - a ≤ r
    · have hsum : a + (b - a) = b := by omega
      simp only [code, if_pos hs, endpoints, hsum, if_pos hb]
    · have hsum : b + (N - (b - a)) = N + a := by omega
      have hwrap : ¬N + a < N := by omega
      simp only [code, if_neg hs, endpoints, hsum, if_neg hwrap, show N + a - N = a by omega]
  have hcard := Finset.card_le_card_of_injOn (s := lowPairs N r h w)
    (t := (Icc 1 r) ×ˢ range N) code
    (by
      rintro ⟨a, b⟩ hab
      obtain ⟨hab', hb⟩ := bounds hab
      have hwide := hwidth hab
      change code (a, b) ∈ (Icc 1 r) ×ˢ range N
      by_cases hs : b - a ≤ r
      · simp only [code, if_pos hs, mem_product, mem_Icc, mem_range]
        exact ⟨⟨by omega, hs⟩, by omega⟩
      · simp only [code, if_neg hs, mem_product, mem_Icc, mem_range]
        exact ⟨⟨by omega, by omega⟩, hb⟩)
    (by
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
      exact (roundTrip hab).symm.trans ((congrArg endpoints heq).trans (roundTrip hcd)))
  simpa [card_product, Nat.card_Icc] using hcard

private theorem constant_shell_lower {N r h m : ℕ} {w : ℕ → ℤ}
    (hvalue : ∀ {a b c : ℕ}, a < N → b < N → c < N → a + c = b + m →
      w a + w c - w b = (h : ℤ) - r - 1) :
    (m - 1) * (N - m - 1) ≤ (shellTriples N r h w).card := by
  let triple (ag : ℕ × ℕ) : ℕ × ℕ × ℕ := (ag.1, ag.1 + ag.2, m + ag.2)
  have hcard := Finset.card_le_card_of_injOn
    (s := Icc 1 (m - 1) ×ˢ Icc 1 (N - m - 1)) (t := shellTriples N r h w) triple
    (by
      rintro ⟨a, g⟩ hag
      change (a, g) ∈ Icc 1 (m - 1) ×ˢ Icc 1 (N - m - 1) at hag
      simp only [mem_product, mem_Icc] at hag
      obtain ⟨⟨ha, ham⟩, ⟨hg, hgm⟩⟩ := hag
      have hc : m + g < N := by omega
      have hb : a + g < N := by omega
      have haN : a < N := by omega
      change (a, a + g, m + g) ∈ shellTriples N r h w
      simp only [shellTriples, mem_filter, mem_product, mem_range]
      exact ⟨⟨haN, hb, hc⟩, by omega, by omega, by omega, hvalue haN hb hc (by omega)⟩)
    (by
      rintro ⟨a, g⟩ _ ⟨b, k⟩ _ heq
      have ha : a = b := congrArg Prod.fst heq
      have hg : m + g = m + k := congrArg (fun p => p.2.2) heq
      exact Prod.ext ha (by omega))
  simpa [card_product, Nat.card_Icc] using hcard

private theorem constant_count_bound {N r h : ℕ} {w : ℕ → ℤ}
    (hN : 2 * r + 4 ≤ N)
    (hconstant : (h = 0 ∧ ∀ t ≤ N, w t = -(t : ℤ)) ∨
      (h = N ∧ ∀ t ≤ N, w t = (t : ℤ))) :
    (lowPairs N r h w).card + constantCount N r h ≤
      (shellTriples N r h w).card + (r + 1) ^ 2 := by
  have hlow : (lowPairs N r h w).card ≤ r * N := by
    apply constant_low_bound hN
    intro a b hab
    obtain ⟨hm, hab', hnear⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hm
    have haN := (mem_range.mp ha).le
    have hbN := (mem_range.mp hb).le
    rcases hconstant with ⟨hh, hw⟩ | ⟨hh, hw⟩
    · rw [hh, hw a haN, hw b hbN] at hnear
      omega
    · rw [hh, hw a haN, hw b hbN] at hnear
      omega
  have hshell : r * (N - r - 2) ≤ (shellTriples N r h w).card := by
    rcases hconstant with ⟨hh, hw⟩ | ⟨hh, hw⟩ <;> subst h
    · have hcount := constant_shell_lower (N := N) (r := r) (h := 0) (w := w)
        (m := r + 1) (by
          intro a b c ha hb hc heq
          rw [hw a ha.le, hw b hb.le, hw c hc.le]
          omega)
      simpa only [show r + 1 - 1 = r by omega, show N - (r + 1) - 1 = N - r - 2 by omega]
        using hcount
    · have hcount := constant_shell_lower (N := N) (r := r) (h := N) (w := w)
        (m := N - r - 1) (by
          intro a b c ha hb hc heq
          rw [hw a ha.le, hw b hb.le, hw c hc.le]
          omega)
      rw [show N - r - 1 - 1 = N - r - 2 by omega,
        show N - (N - r - 1) - 1 = r by omega, Nat.mul_comm] at hcount
      exact hcount
  have hconst : constantCount N r h ≤ 1 := by
    unfold constantCount
    split <;> omega
  calc
    _ ≤ r * N + 1 := Nat.add_le_add hlow hconst
    _ = r * (N - r - 2) + (r + 1) ^ 2 := by
      have hsum : N - r - 2 + (r + 2) = N := by omega
      have hmul := congrArg (fun k : ℕ => r * k) hsum
      nlinarith only [hmul]
    _ ≤ _ := Nat.add_le_add_right hshell _

end HammingThree

namespace HammingThree

private theorem return_pair_of_nonconstant {N h : ℕ} {w : ℕ → ℤ}
    (hh : 0 < h) (hhN : h < N) (hzero : w 0 = 0) (hend : w N = 2*(h : ℤ)-N)
    (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1) :
    ∃ a, a+2 ≤ N ∧ w (a+2) = w a := by
  by_contra hn
  have hsame (i : ℕ) (hi : i < N) : w (i+1) - w i = w 1 := by
    induction i with
    | zero => simp [hzero]
    | succ i ih =>
      have hp := ih (by omega)
      have hno : w (i+1+1) ≠ w i := fun he => hn ⟨i, by omega, he⟩
      rcases hstep i (by omega) with h | h <;>
        rcases hstep (i+1) hi with h' | h' <;> omega
  have hvals (i : ℕ) (hi : i ≤ N) : w i = (i : ℤ) * w 1 := by
    induction i with
    | zero => simp [hzero]
    | succ i ih =>
      have hp := ih (by omega)
      have hd := hsame i (by omega)
      push_cast
      rw [add_mul, one_mul, ← hp]
      omega
  have hfull := hvals N (Nat.le_refl N)
  rcases hstep 0 (by omega) with h | h
  · rw [h, hzero, zero_add, mul_one] at hfull
    omega
  · rw [h, hzero, zero_sub, mul_neg, mul_one] at hfull
    omega

private theorem abstract_three_count {N r h : ℕ} {w : ℕ → ℤ}
    (hn : 2*r+4 ≤ N) (hh : h ≤ N) (hzero : w 0 = 0) (hend : w N = 2*(h : ℤ)-N)
    (hstep : ∀ i < N, w (i+1) = w i + 1 ∨ w (i+1) = w i - 1) :
    (lowPairs N r h w).card + constantCount N r h ≤
      (shellTriples N r h w).card + (r+1)^2 := by
  induction r generalizing N h w with
  | zero =>
    have hbase := lowPairs_zero_bound hh hzero hend hstep
    simpa using hbase.trans (Nat.le_add_left 1 (shellTriples N 0 h w).card)
  | succ r ih =>
    have hpos : 0 < r+1 := by omega
    by_cases hh0 : h = 0
    · apply constant_count_bound hn
      left
      refine ⟨hh0, fun t ht => ?_⟩
      have h1 := reverse_interval_bounds hstep (Nat.zero_le t) ht
      have h2 := reverse_interval_bounds hstep ht (Nat.le_refl N)
      omega
    by_cases hhN : h = N
    · apply constant_count_bound hn
      right
      refine ⟨hhN, fun t ht => ?_⟩
      have h1 := reverse_interval_bounds hstep (Nat.zero_le t) ht
      have h2 := reverse_interval_bounds hstep ht (Nat.le_refl N)
      omega
    have at_pair {v : ℕ → ℤ} {H a : ℕ} (hH : 0 < H) (hHN : H < N)
        (h0 : v 0 = 0) (hN : v N = 2*(H : ℤ)-N)
        (hs : ∀ i < N, v (i+1) = v i + 1 ∨ v (i+1) = v i - 1)
        (ha : a+2 < N) (hr : v (a+2) = v a) :
        (lowPairs N (r+1) H v).card + constantCount N (r+1) H ≤
          (shellTriples N (r+1) H v).card + (r+1+1)^2 := by
      have h0' : deleteTwoWalk a v 0 = 0 := by simp [deleteTwoWalk, deleteTwoCut, h0]
      have hN' : deleteTwoWalk a v (N-2) = 2*((H-1 : ℕ) : ℤ)-(N-2 : ℕ) := by
        have hindex : N-2+2 = N := by omega
        rw [deleteTwoWalk, deleteTwoCut, if_neg (by omega), hindex, hN]
        omega
      have hp := ih (N := N-2) (h := H-1) (w := deleteTwoWalk a v)
        (by omega) (by omega) h0' hN' (deleteTwo_step ha hr hs)
      exact deleteTwo_count_step cutBoundAt_holds hn ha hpos hH h0 hN hr hs (by simpa using hp)
    obtain ⟨a, ha, hret⟩ := return_pair_of_nonconstant (by omega) (by omega) hzero hend hstep
    by_cases hai : a+2 < N
    · exact at_pair (by omega) (by omega) hzero hend hstep hai hret
    · have hrev : reverseSignedPrefix N w 2 = reverseSignedPrefix N w 0 := by
        have ha' : N-2 = a := by omega
        have hN' : a+2 = N := by omega
        rw [hN'] at hret
        simp [reverseSignedPrefix, ha', ← hret]
      have hp := at_pair (v := reverseSignedPrefix N w) (H := N-h) (a := 0)
        (by omega) (by omega) (reverseSignedPrefix_start N w)
        (reverseSignedPrefix_endpoint hh hzero hend) (reverseSignedPrefix_step hstep)
        (by omega) hrev
      rw [lowPairs_reverse_card hh hzero hend, shellTriples_reverse_card hh hend,
        constantCount_reverse hh] at hp
      exact hp

end HammingThree

namespace HammingThree

private def threeInside {N : ℕ} (a b : ℕ) (i : Fin N) : Fin 2 :=
  if a ≤ i.val ∧ i.val < b then 1 else 0

private def threeOutside {N : ℕ} (a b : ℕ) (i : Fin N) : Fin 2 :=
  if a ≤ i.val ∧ i.val < b then 0 else 1

private theorem threeOpposite {a b : Fin 2} (hne : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem threePairWord_of_two_jumps {N : ℕ} (x : Fin N → Fin 2)
    (hx : (jumpPositions x).card = 2) :
    ∃ a b : ℕ, a < b ∧ b < N ∧
      (x = threeInside a b ∨ x = threeOutside a b) := by
  have hc : ∃ j l : Fin N, j.val < l.val ∧ jumpPositions x = {j, l} := by
    obtain ⟨j, l, hjl, hj⟩ := card_eq_two.mp hx
    rcases lt_or_gt_of_ne (fun he => hjl (Fin.ext he)) with h | h
    · exact ⟨j, l, h, hj⟩
    · exact ⟨l, j, h, by rw [hj, Finset.pair_comm]⟩
  obtain ⟨j, l, hjl, hj⟩ := hc
  obtain ⟨a, ha, hja⟩ := mem_jumpPositions.mp (show j ∈ jumpPositions x by simp [hj])
  obtain ⟨b, hb, hlb⟩ := mem_jumpPositions.mp (show l ∈ jumpPositions x by simp [hj])
  have hp (i : Fin N) (hi : i.val < a.val) : x i = x j := by
    apply (eq_of_no_jump_between (x := x) (a := i) (b := j) (by omega) ?_).symm
    intro u hu huj
    simp only [hj, mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> omega
  have hm (i : Fin N) (h₁ : a.val ≤ i.val) (h₂ : i.val < b.val) : x i = x a := by
    apply eq_of_no_jump_between h₁
    intro u hu hui
    simp only [hj, mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> omega
  have hs (i : Fin N) (hi : b.val ≤ i.val) : x i = x b := by
    apply eq_of_no_jump_between hi
    intro u hu hui
    simp only [hj, mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> omega
  have hja' : x j = x b := finTwo_eq_of_two_ne hja
    (fun h => hlb ((hm l (by omega) (by omega)).trans h.symm))
  refine ⟨a.val, b.val, by omega, b.isLt, ?_⟩
  rcases threeOpposite hja with ⟨hj0, ha1⟩ | ⟨hj1, ha0⟩
  · left
    funext i
    by_cases h₁ : i.val < a.val
    · simp [threeInside, hp i h₁, hj0, show ¬ a.val ≤ i.val by omega]
    · have h₁' : a.val ≤ i.val := by omega
      by_cases h₂ : i.val < b.val
      · simp [threeInside, hm i h₁' h₂, ha1, h₁', h₂]
      · simp [threeInside, hs i (by omega), ← hja', hj0, h₂]
  · right
    funext i
    by_cases h₁ : i.val < a.val
    · simp [threeOutside, hp i h₁, hj1, show ¬ a.val ≤ i.val by omega]
    · have h₁' : a.val ≤ i.val := by omega
      by_cases h₂ : i.val < b.val
      · simp [threeOutside, hm i h₁' h₂, ha0, h₁', h₂]
      · simp [threeOutside, hs i (by omega), ← hja', hj1, h₂]

private theorem signedPrefix_zero (N : ℕ) (z : Fin N → Fin 2) : signedPrefix z 0 = 0 := by
  simp [signedPrefix]

private theorem ones_eq_sum {N : ℕ} (z : Fin N → Fin 2) :
    (ones z : ℤ) = ∑ i : Fin N, (if z i = 1 then 1 else 0 : ℤ) := by
  simp [ones, Finset.sum_boole]

private theorem threeInside_dist {N : ℕ} (z : Fin N → Fin 2) {a b : ℕ} (hab : a ≤ b) :
    (hammingDist (threeInside a b) z : ℤ) =
      (ones z : ℤ) - (signedPrefix z b - signedPrefix z a) := by
  simp only [ones_eq_sum, signedPrefix, hammingDist_int_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases bit_eq_zero_or_one (z i) with h | h <;>
    by_cases ha : i.val < a <;> by_cases hb : i.val < b <;>
    simp [threeInside, mismatch, h, ha, hb, show a ≤ i.val ↔ ¬ i.val < a by omega] <;> omega

private theorem threeOutside_dist {N : ℕ} (z : Fin N → Fin 2) {a b : ℕ} (hab : a ≤ b) :
    (hammingDist (threeOutside a b) z : ℤ) =
      (N : ℤ) - ones z + (signedPrefix z b - signedPrefix z a) := by
  have h : (hammingDist (threeOutside a b) z : ℤ) +
      (hammingDist (threeInside a b) z : ℤ) = N := by
    simp only [hammingDist_int_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin N, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases bit_eq_zero_or_one (z i) with h | h <;>
          by_cases hi : a ≤ i.val ∧ i.val < b <;>
          simp [threeInside, threeOutside, mismatch, h, hi]
      _ = _ := by simp
  rw [threeInside_dist z hab] at h
  omega

private def choosePairWord {N : ℕ} (z : Fin N → Fin 2) (r : ℕ) (ab : ℕ × ℕ) : Fin N → Fin 2 :=
  if (ones z : ℤ) - r ≤ signedPrefix z ab.2 - signedPrefix z ab.1 then
    threeInside ab.1 ab.2 else threeOutside ab.1 ab.2

open OMA.S_mo_491521 in
private theorem lowWords_le_pairs {N r : ℕ} (z : Fin N → Fin 2) (hn : 2*r+4 ≤ N) :
    ((univ : Finset (Fin N → Fin 2)).filter (fun x => jumps x < 3 ∧ hammingDist x z ≤ r)).card ≤
      constantCount N r (ones z) + (lowPairs N r (ones z) (signedPrefix z)).card := by
  classical
  let pairs := lowPairs N r (ones z) (signedPrefix z)
  let constants : Finset (Fin N → Fin 2) :=
    if ones z ≤ r then {fun _ => 0} else if N ≤ ones z + r then {fun _ => 1} else ∅
  have hconstants : constants.card = constantCount N r (ones z) := by
    by_cases hzero : ones z ≤ r <;> by_cases hone : N ≤ ones z + r <;>
      simp [constants, constantCount, hzero, hone]
  have hinside {a b : ℕ} (ha : a < b) (hb : b < N)
      (hd : hammingDist (threeInside a b) z ≤ r) :
      (threeInside a b : Fin N → Fin 2) ∈ pairs.image (choosePairWord z r) := by
    have hv := threeInside_dist z (Nat.le_of_lt ha)
    have hp : (ones z : ℤ) - r ≤ signedPrefix z b - signedPrefix z a := by omega
    apply mem_image.mpr
    refine ⟨(a,b), ?_, by simp [choosePairWord, hp]⟩
    simp only [pairs, lowPairs, mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, hb⟩, ha, Or.inl hp⟩
  have houtside {a b : ℕ} (ha : a < b) (hb : b < N)
      (hd : hammingDist (threeOutside a b) z ≤ r) :
      (threeOutside a b : Fin N → Fin 2) ∈ pairs.image (choosePairWord z r) := by
    have hv := threeOutside_dist z (Nat.le_of_lt ha)
    have hp : signedPrefix z b - signedPrefix z a ≤ (ones z : ℤ) + r - N := by omega
    have hnp : ¬ (ones z : ℤ) - r ≤ signedPrefix z b - signedPrefix z a := by omega
    apply mem_image.mpr
    refine ⟨(a,b), ?_, by simp [choosePairWord, hnp]⟩
    simp only [pairs, lowPairs, mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, hb⟩, ha, Or.inr hp⟩
  calc
    _ ≤ (constants ∪ pairs.image (choosePairWord z r)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨_, hj, hd⟩ := mem_filter.mp hx
      by_cases ht : jumps x < 2
      · obtain ⟨t, htN, hx | hx⟩ := exists_cut_of_jumps_lt_two (by omega) x ht
        · by_cases hz : t = 0
          · subst t
            have hword : x = threeOutside 0 0 := by
              rw [hx]
              funext i
              simp [cutWord, threeOutside]
            rw [hword] at hd ⊢
            have hv := threeOutside_dist z (Nat.le_refl 0)
            have hp : ¬ ones z ≤ r := by omega
            have hone : N ≤ ones z + r := by omega
            apply mem_union_left
            simp [constants, hp, hone, threeOutside, funext_iff]
          · have hword : x = threeOutside 0 t := by
              rw [hx]
              funext i
              simp [cutWord, threeOutside]
            rw [hword] at hd ⊢
            exact mem_union_right _ (houtside (by omega) htN hd)
        · by_cases hz : t = 0
          · subst t
            have hword : x = threeInside 0 0 := by
              rw [hx]
              funext i
              simp [reverseCutWord, threeInside]
            rw [hword] at hd ⊢
            have hv := threeInside_dist z (Nat.le_refl 0)
            have hp : ones z ≤ r := by omega
            apply mem_union_left
            simp [constants, hp, threeInside, funext_iff]
          · have hword : x = threeInside 0 t := by
              rw [hx]
              funext i
              simp [reverseCutWord, threeInside]
            rw [hword] at hd ⊢
            exact mem_union_right _ (hinside (by omega) htN hd)
      · have hc : (jumpPositions x).card = 2 := by
          change (jumpPositions x).card < 3 at hj
          change ¬ (jumpPositions x).card < 2 at ht
          omega
        obtain ⟨a, b, ha, hb, he | he⟩ := threePairWord_of_two_jumps x hc
        · rw [he] at hd ⊢
          exact mem_union_right _ (hinside ha hb hd)
        · rw [he] at hd ⊢
          exact mem_union_right _ (houtside ha hb hd)
    _ ≤ constants.card + (pairs.image (choosePairWord z r)).card := card_union_le _ _
    _ ≤ constantCount N r (ones z) + pairs.card := by
      rw [hconstants]
      exact Nat.add_le_add_left card_image_le _

end HammingThree

open Finset

namespace HammingThree

private def shellWord {N : ℕ} (a b c : ℕ) (i : Fin N) : Fin 2 :=
  if i.val < a ∨ (b ≤ i.val ∧ i.val < c) then 1 else 0

private def shellMismatch (x z : Fin 2) : ℤ := if x ≠ z then 1 else 0

private theorem shellHammingDist_int_sum {N : ℕ} (x z : Fin N → Fin 2) :
    (hammingDist x z : ℤ) = ∑ i : Fin N, shellMismatch (x i) (z i) := by
  simp only [hammingDist, shellMismatch, Finset.sum_boole]

private theorem shellBit_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private theorem shellWord_dist {N a b c : ℕ} (z : Fin N → Fin 2)
    (hab : a < b) (hbc : b < c) :
    (hammingDist (shellWord a b c) z : ℤ) =
      (ones z : ℤ) - (signedPrefix z a + signedPrefix z c - signedPrefix z b) := by
  have hOnes : (ones z : ℤ) = ∑ i : Fin N, shellMismatch 0 (z i) := by
    rw [ones, ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    rcases shellBit_eq_zero_or_one (z i) with hi | hi <;> simp [shellMismatch, hi]
  simp only [shellHammingDist_int_sum, hOnes, signedPrefix, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hia : i.val < a
  · have hib : i.val < b := by omega
    have hic : i.val < c := by omega
    rcases shellBit_eq_zero_or_one (z i) with hi | hi <;>
      simp [shellWord, shellMismatch, hia, hib, hic, hi]
  · by_cases hib : i.val < b
    · have hic : i.val < c := by omega
      simp [shellWord, hia, hib, hic, Nat.not_le.mpr hib]
    · have hbi : b ≤ i.val := by omega
      by_cases hic : i.val < c
      · rcases shellBit_eq_zero_or_one (z i) with hi | hi <;>
          simp [shellWord, shellMismatch, hia, hib, hbi, hic, hi]
      · simp [shellWord, hia, hib, hic]

private def shellJumpPositions {N : ℕ} (x : Fin N → Fin 2) : Finset (Fin N) :=
  univ.filter (fun i : Fin N => ∃ j : Fin N, j.val = i.val + 1 ∧ x i ≠ x j)

private theorem shellMem_jumpPositions {N : ℕ} {x : Fin N → Fin 2} {i : Fin N} :
    i ∈ shellJumpPositions x ↔ ∃ j : Fin N, j.val = i.val + 1 ∧ x i ≠ x j := by
  simp [shellJumpPositions]

private theorem shellMem_jumpPositions_word {N a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < N) (i : Fin N) :
    i ∈ shellJumpPositions (shellWord a b c) ↔
      i.val + 1 = a ∨ i.val + 1 = b ∨ i.val + 1 = c := by
  rw [shellMem_jumpPositions]
  constructor
  · rintro ⟨j, hj, hne⟩
    by_contra! h
    have ha' : i.val < a ↔ j.val < a := by omega
    have hb' : b ≤ i.val ↔ b ≤ j.val := by omega
    have hc' : i.val < c ↔ j.val < c := by omega
    exact hne (by simp only [shellWord, ha', hb', hc'])
  · intro h
    have hnext : i.val + 1 < N := by omega
    refine ⟨⟨i.val + 1, hnext⟩, rfl, ?_⟩
    simp only [shellWord]
    rcases h with ha | hb | hc'
    · rw [if_pos (show i.val < a ∨ (b ≤ i.val ∧ i.val < c) by omega),
        if_neg (show ¬ (i.val + 1 < a ∨ (b ≤ i.val + 1 ∧ i.val + 1 < c)) by omega)]
      decide
    · rw [if_neg (show ¬ (i.val < a ∨ (b ≤ i.val ∧ i.val < c)) by omega),
        if_pos (show i.val + 1 < a ∨ (b ≤ i.val + 1 ∧ i.val + 1 < c) by omega)]
      decide
    · rw [if_pos (show i.val < a ∨ (b ≤ i.val ∧ i.val < c) by omega),
        if_neg (show ¬ (i.val + 1 < a ∨ (b ≤ i.val + 1 ∧ i.val + 1 < c)) by omega)]
      decide

private theorem shellWord_jumps {N a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hc : c < N) :
    OMA.S_mo_491521.jumps (shellWord a b c : Fin N → Fin 2) = 3 := by
  let p : Fin N := ⟨a - 1, by omega⟩
  let q : Fin N := ⟨b - 1, by omega⟩
  let t : Fin N := ⟨c - 1, by omega⟩
  have hset : shellJumpPositions (shellWord a b c) = {p, q, t} := by
    ext i
    rw [shellMem_jumpPositions_word hab hbc hc, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    simp only [Fin.ext_iff, p, q, t]
    omega
  have hp : p ∉ ({q, t} : Finset (Fin N)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p, q, t]
    omega
  have hqt : q ≠ t := by
    intro h
    have hval := congrArg Fin.val h
    change b - 1 = c - 1 at hval
    omega
  change (shellJumpPositions (shellWord a b c : Fin N → Fin 2)).card = 3
  rw [hset, Finset.card_insert_of_notMem hp, Finset.card_pair_eq_two_iff.mpr hqt]

/-- A triple of shell cuts gives a distinct three-jump word starting with one. -/
private theorem shellTriples_card_le {N r : ℕ} (z : Fin N → Fin 2) (hN : 0 < N) :
    (shellTriples N r (ones z) (signedPrefix z)).card ≤
      (univ.filter (fun x : Fin N → Fin 2 =>
        (OMA.S_mo_491521.jumps x = 3 ∧ hammingDist x z = r + 1) ∧ x ⟨0, hN⟩ = 1)).card := by
  have hcuts {a b c : ℕ} (ht : (a, b, c) ∈ shellTriples N r (ones z) (signedPrefix z)) :
      0 < a ∧ a < b ∧ b < c ∧ c < N ∧
        signedPrefix z a + signedPrefix z c - signedPrefix z b = (ones z : ℤ) - r - 1 := by
    simp only [shellTriples, mem_filter, mem_product, mem_range] at ht
    exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.1.2.2, ht.2.2.2.2⟩
  apply Finset.card_le_card_of_injOn (fun abc : ℕ × ℕ × ℕ =>
    (shellWord abc.1 abc.2.1 abc.2.2 : Fin N → Fin 2))
  · rintro ⟨a, b, c⟩ ht
    obtain ⟨ha, hab, hbc, hc, hw⟩ := hcuts ht
    have hdist := shellWord_dist z hab hbc
    have hr : hammingDist (shellWord a b c) z = r + 1 := by omega
    exact mem_filter.mpr ⟨mem_univ _, ⟨shellWord_jumps ha hab hbc hc, hr⟩,
      by simp [shellWord, ha]⟩
  · rintro ⟨a, b, c⟩ ht ⟨d, e, f⟩ hu he
    obtain ⟨ha, hab, hbc, hc, _⟩ := hcuts ht
    obtain ⟨_, hde, hef, hf, _⟩ := hcuts hu
    change (shellWord a b c : Fin N → Fin 2) = shellWord d e f at he
    have hcut (n : ℕ) (hn : 0 < n) (hnN : n < N) (h : n = a ∨ n = b ∨ n = c) :
        n = d ∨ n = e ∨ n = f := by
      let i : Fin N := ⟨n - 1, by omega⟩
      have hi : i.val + 1 = n := by
        change n - 1 + 1 = n
        omega
      have hm := (shellMem_jumpPositions_word hab hbc hc i).mpr (by rwa [hi])
      rw [he] at hm
      have h' := (shellMem_jumpPositions_word hde hef hf i).mp hm
      rwa [hi] at h'
    have hA := hcut a ha (by omega) (Or.inl rfl)
    have hB := hcut b (by omega) (by omega) (Or.inr (Or.inl rfl))
    have hC := hcut c (by omega) hc (Or.inr (Or.inr rfl))
    have h₁ : a = d := by omega
    have h₂ : b = e := by omega
    have h₃ : c = f := by omega
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

end HammingThree

namespace HammingThree

private theorem signedPrefix_step {N : ℕ} (z : Fin N → Fin 2) {t : ℕ} (ht : t < N) :
    signedPrefix z (t+1) = signedPrefix z t + 1 ∨
      signedPrefix z (t+1) = signedPrefix z t - 1 := by
  let j : Fin N := ⟨t,ht⟩
  have he : signedPrefix z (t+1) - signedPrefix z t = (if z j = 1 then 1 else -1) := by
    unfold signedPrefix
    rw [← sum_sub_distrib]
    rw [sum_eq_single j]
    · simp [j]
    · intro i _ hij
      have hi : i.val ≠ t := fun h => hij (Fin.ext h)
      by_cases hlt : i.val < t
      · simp [hlt, show i.val < t+1 by omega]
      · simp [hlt, show ¬ i.val < t+1 by omega]
    · simp
  split at he <;> omega

private theorem signedPrefix_end {N : ℕ} (z : Fin N → Fin 2) :
    signedPrefix z N = 2*(ones z : ℤ)-N := by
  have he (i : Fin N) : (if i.val < N then if z i = 1 then (1 : ℤ) else -1 else 0) =
      2 * (if z i = 1 then 1 else 0) - 1 := by
    by_cases hi : z i = 1 <;> simp [hi, i.isLt]
  unfold signedPrefix
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← ones_eq_sum]
  simp

private theorem allowance_three_value (r : ℕ) : r+1 + 2*(r+1).choose 2 = (r+1)^2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

open OMA.S_mo_491521 in
private theorem three_jump_ball (m r : ℕ) (z : Fin (m+3) → Fin 2) (hn : 2*r+4 ≤ m+3) :
    (∑ e ∈ range (r+1), (m+3).choose e) ≤ (r+1)^2 +
      (univ.filter (fun x : Fin (m+3) → Fin 2 => 3 ≤ jumps x ∧ hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        (jumps x = 3 ∧ hammingDist x z = r+1) ∧ x 0 = 1)).card := by
  have hh : ones z ≤ m+3 := by
    unfold ones
    simpa using card_le_card (filter_subset (fun i : Fin (m+3) => z i = 1) univ)
  have habs := abstract_three_count hn hh (signedPrefix_zero _ z) (signedPrefix_end z)
    (fun _ hi => signedPrefix_step z hi)
  have hlow := lowWords_le_pairs z hn
  have hshell := shellTriples_card_le (r := r) z (by omega : 0 < m+3)
  change (shellTriples (m+3) r (ones z) (signedPrefix z)).card ≤
    (univ.filter (fun x : Fin (m+3) → Fin 2 =>
      (jumps x = 3 ∧ hammingDist x z = r+1) ∧ x 0 = 1)).card at hshell
  have hs : (∑ e ∈ range (r+1), (m+3).choose e) =
      (univ.filter (fun x : Fin (m+3) → Fin 2 => jumps x < 3 ∧ hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (m+3) → Fin 2 => 3 ≤ jumps x ∧ hammingDist x z ≤ r)).card := by
    rw [← hammingBall_card z]
    simpa only [filter_filter, not_lt, and_comm] using
      (card_filter_add_card_filter_not
        (s := univ.filter fun x => hammingDist x z ≤ r) (fun x => jumps x < 3)).symm
  rw [hs]
  omega

end HammingThree


/-!
Internal replay of @para1lel's length-uniform cutoff-three result in #227400.
The new lemmas at the bottom transfer the bound to both anchors in the sparse
branch and expose the exact equivalence between volume and ball-count forms.
-/
namespace HammingThree

open Finset OMA.S_mo_491521

private def invertWord {n : ℕ} (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => 1 - x i

private theorem invert_ne (x y : Fin 2) : 1 - x ≠ 1 - y ↔ x ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem invert_invol {n : ℕ} (x : Fin n → Fin 2) : invertWord (invertWord x) = x := by
  funext i
  change 1 - (1 - x i) = x i
  generalize x i = a
  fin_cases a <;> decide

private theorem invert_jumps {n : ℕ} (x : Fin n → Fin 2) :
    jumps (invertWord x) = jumps x := by
  simp only [jumps, invertWord, invert_ne]

private theorem invert_dist {n : ℕ} (x z : Fin n → Fin 2) :
    hammingDist (invertWord x) (invertWord z) = hammingDist x z := by
  simp only [hammingDist, invertWord, invert_ne]

private theorem count_invert {n : ℕ} (p : (Fin n → Fin 2) → Prop) [DecidablePred p] :
    (univ.filter (fun x => p (invertWord x))).card = (univ.filter p).card := by
  refine card_bij (fun x _ => invertWord x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    rw [← invert_invol x, ← invert_invol y, h]
  · intro x hx
    refine ⟨invertWord x, ?_, invert_invol x⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [invert_invol] using (mem_filter.mp hx).2⟩

/-- The sparse and dense count forms are equivalent at every positive cutoff. -/
theorem residual_count_iff (m k r allowance : ℕ) (b : Fin 2)
    (z : Fin (m+3) → Fin 2) (hk : 0 < k) :
    (volume (m+3) (k-1) r z ≤ allowance +
      (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        hammingDist x z = r+1 ∧ jumps x = k ∧ x 0 ≠ b)).card) ↔
    ((∑ e ∈ range (r+1), (m+3).choose e) ≤ allowance +
      (univ.filter (fun x : Fin (m+3) → Fin 2 => k ≤ jumps x ∧ hammingDist x z ≤ r)).card +
      (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        hammingDist x z = r+1 ∧ jumps x = k ∧ x 0 ≠ b)).card) := by
  let hi := (univ.filter (fun x : Fin (m+3) → Fin 2 => k ≤ jumps x ∧ hammingDist x z ≤ r)).card
  have hn (x : Fin (m+3) → Fin 2) : (¬ jumps x ≤ k-1) ↔ k ≤ jumps x := by omega
  have hpart : (∑ e ∈ range (r+1), (m+3).choose e) = volume (m+3) (k-1) r z + hi := by
    rw [← hammingBall_card z]
    unfold volume hi
    simpa only [filter_filter, hn, and_comm] using
      (card_filter_add_card_filter_not
        (s := univ.filter fun x => hammingDist x z ≤ r) (fun x => jumps x ≤ k-1)).symm
  change _ ↔ _ ≤ allowance + hi + _
  rw [hpart]
  omega

theorem cutoff_three_both_anchors (m r : ℕ) (b : Fin 2)
    (z : Fin (m+3) → Fin 2) (hn : 2*r+4 ≤ m+3) :
    volume (m+3) 2 r z ≤ (r+1)^2 +
      (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        hammingDist x z = r+1 ∧ jumps x = 3 ∧ x 0 ≠ b)).card := by
  have one_anchor (z' : Fin (m+3) → Fin 2) :
      volume (m+3) 2 r z' ≤ (r+1)^2 +
        (univ.filter (fun x : Fin (m+3) → Fin 2 =>
          hammingDist x z' = r+1 ∧ jumps x = 3 ∧ x 0 = 1)).card := by
    have h0 (a : Fin 2) : a ≠ 0 ↔ a = 1 := by fin_cases a <;> decide
    have h := (residual_count_iff m 3 r ((r+1)^2) 0 z' (by decide)).mpr
    simpa only [Nat.reduceSub, h0] using
      h (by simpa only [h0, and_assoc, and_left_comm, and_comm] using three_jump_ball m r z' hn)
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> decide
  rcases hb with rfl | rfl
  · have h0 (a : Fin 2) : a ≠ 0 ↔ a = 1 := by fin_cases a <;> decide
    simpa only [h0] using one_anchor z
  · have hv : volume (m+3) 2 r (invertWord z) = volume (m+3) 2 r z := by
      unfold volume
      rw [← count_invert (fun x => jumps x ≤ 2 ∧ hammingDist x (invertWord z) ≤ r)]
      simp only [invert_dist, invert_jumps]
    have hs : (univ.filter (fun x : Fin (m+3) → Fin 2 =>
        hammingDist x (invertWord z) = r+1 ∧ jumps x = 3 ∧ x 0 = 1)).card =
        (univ.filter (fun x : Fin (m+3) → Fin 2 =>
          hammingDist x z = r+1 ∧ jumps x = 3 ∧ x 0 ≠ 1)).card := by
      rw [← count_invert (fun x => hammingDist x (invertWord z) = r+1 ∧ jumps x = 3 ∧ x 0 = 1)]
      have h1 (a : Fin 2) : 1 - a = 1 ↔ a ≠ 1 := by fin_cases a <;> decide
      simp only [invert_dist, invert_jumps,
        show ∀ x : Fin (m+3) → Fin 2, invertWord x 0 = 1-x 0 from fun _ => rfl, h1]
    simpa only [hv, hs] using one_anchor (invertWord z)


end HammingThree
end

namespace OMA.R_mo_491521_R3_H1_R1

open Finset OMA.S_mo_491521

/-- Cutoff four, with either shell anchor. -/
def H1 : Prop := ∀ (m k r : ℕ), 4 ≤ k → k ≤ 4 → k ≤ 2*r+1 → 2*r+4 ≤ m+3 →
  m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → 3*r ≤ m+3 →
  ∀ (b : Fin 2) (z : Fin (m+3) → Fin 2), jumps z+2 < k+2*r →
  let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
  let L:=r+1-k/2+2
  (¬ ∃ a : ℕ, a+L ≤ m+3 ∧ ∀ j : ℕ, j < L → bit (a+j)=bit a) →
  let C:=Nat.choose
  let allowance (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2
    (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧
    (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,
      let A:=C (e-1) (a-1)
      let B:=C (q+j-e-1) (a-1)
      C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ allowance N k r) ∨ (∑ t ∈ range N,min
      (if t=0 then 1 else ∑ w ∈ range r,
        (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))
      (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),
        C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ allowance N k r
  (¬ covered (m+3) k r (jumps z)) →
  volume (m+3) (k-1) r z ≤ allowance (m+3) k r+
    (univ.filter (fun x : Fin (m+3) → Fin 2 => hammingDist x z=r+1 ∧ jumps x=k ∧ x 0≠b)).card

/-- The higher cutoffs in the sparse-radius branch. -/
def H2 : Prop := ∀ (m k r : ℕ), 5 ≤ k → k ≤ 2*r+1 → 2*r+4 ≤ m+3 →
  m+3 ≤ (k+2*r-2)*(r+1-k/2+1) → 3*r ≤ m+3 →
  ∀ (b : Fin 2) (z : Fin (m+3) → Fin 2), jumps z+2 < k+2*r →
  let bit (i : ℕ) : Fin 2 := if p : i < m+3 then z ⟨i,p⟩ else 0
  let L:=r+1-k/2+2
  (¬ ∃ a : ℕ, a+L ≤ m+3 ∧ ∀ j : ℕ, j < L → bit (a+j)=bit a) →
  let C:=Nat.choose
  let allowance (N k r : ℕ) := ∑ l ∈ range (k/2),C (N-r-2) l*
    (C (r+1) (l+1)+2*∑ j ∈ range (k-(2*l+2)),C (r+1) (l+2+j))
  let covered (N k r J : ℕ) := let q:=J+(J+(k-1))%2
    (∃ u : ℕ, u<r ∧ r<q ∧ q+2*u+1=k+2*r ∧
    (∑ j ∈ range (u+1), ∑ e ∈ Icc (r-u+j) r, ∑ a ∈ Icc (r-u+j) e,
      let A:=C (e-1) (a-1)
      let B:=C (q+j-e-1) (a-1)
      C (N-q) j*(if j=0 then A*C (q+j-e) a+C e a*B else 2*A*B)) ≤ allowance N k r) ∨ (∑ t ∈ range N,min
      (if t=0 then 1 else ∑ w ∈ range r,
        (C w (t/2)*C (N-1-w-1) ((t-1)/2)+C (N-1-w-1) (t/2)*C w ((t-1)/2)))
      (∑ a ∈ range (J+1),∑ b ∈ range (N-1-J+1),
        C J a*C (N-1-J) b*(if a+b=t ∧ J-a+b≤k-1 then 1 else 0))) ≤ allowance N k r
  (¬ covered (m+3) k r (jumps z)) →
  volume (m+3) (k-1) r z ≤ allowance (m+3) k r+
    (univ.filter (fun x : Fin (m+3) → Fin 2 => hammingDist x z=r+1 ∧ jumps x=k ∧ x 0≠b)).card

theorem main : H1 → H2 → OMA.R_mo_491521_R3.H1 := by
  unfold OMA.R_mo_491521_R3.H1
  dsimp only
  intro hsmall hlarge m k r hlo hhi hlen hmax hdensity b z hj hrun hcovered
  by_cases hk : k = 2
  · subst k
    simpa [Nat.choose_one_right, Finset.sum_range_one] using
      HammingK2BothDensities.cutoff_two_all_anchors z b hlen
  · by_cases hk3 : k = 3
    · subst k
      simpa [Finset.sum_range_one, Nat.reduceDiv, Nat.choose_zero_right,
        HammingThree.allowance_three_value] using
        HammingThree.cutoff_three_both_anchors m r b z hlen
    · by_cases h4 : k ≤ 4
      · exact hsmall m k r (by omega) h4 hhi hlen hmax hdensity b z hj hrun hcovered
      · exact hlarge m k r (by omega) hhi hlen hmax hdensity b z hj hrun hcovered

end OMA.R_mo_491521_R3_H1_R1
