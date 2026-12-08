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

namespace OMA.R_mo_491521_R3_H1_R1

open Finset OMA.S_mo_491521

/-- Cutoffs three and four, with either shell anchor. -/
def H1 : Prop := ∀ (m k r : ℕ), 3 ≤ k → k ≤ 4 → k ≤ 2*r+1 → 2*r+4 ≤ m+3 →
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
  · by_cases h4 : k ≤ 4
    · exact hsmall m k r (by omega) h4 hhi hlen hmax hdensity b z hj hrun hcovered
    · exact hlarge m k r (by omega) hhi hlen hmax hdensity b z hj hrun hcovered

end OMA.R_mo_491521_R3_H1_R1
