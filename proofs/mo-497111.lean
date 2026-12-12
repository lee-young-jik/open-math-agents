import OMAStatements.S_mo_497111

namespace OMA.P_mo_497111
open OMA.S_mo_497111 Finset

variable {n : ℕ} (D : Finset (Fin n)) (infer : Bool)

/-- Charge every candidate once and group only the unsuccessful ones by feedback. -/
lemma splitCost (S : Finset (P n)) (g : P n) (f : Finset (Fin n) → Policy n) :
    ∑ w ∈ S, cost D (.ask g f) w =
      S.card + ∑ r, ∑ w ∈ cell D S g r, cost D (f r) w := by
  have h := sum_fiberwise (S.filter fun w => ¬ D ⊆ reply g w) (reply g)
    (fun w => cost D (f (reply g w)) w)
  simp only [cost, sum_add_distrib, ← card_eq_sum_ones]
  congr 1
  rw [sum_filter] at h
  simp only [ite_not] at h
  rw [← h]
  apply sum_congr rfl
  intro r _
  rw [filter_filter]
  apply sum_congr rfl
  intro w hw
  rw [(mem_filter.mp hw).2.2]

/-- Even a redundant query is allowed in a competitor. If all secrets
continue in one cell, skip that query in the lower-bound argument. -/
lemma lower (t : Policy n) (S : Finset (P n)) (k : ℕ)
    (ht : ∀ w ∈ S, wins D infer t w) :
    value D infer k S ≤ ∑ w ∈ S, cost D t w := by
  classical
  induction t generalizing S k with
  | announce a =>
    have h : ready D infer S := ⟨a, fun w hw => by simpa [wins] using ht w hw⟩
    cases k <;> simp [value, h]
  | ask g f ih =>
    have h (r) : ∀ w ∈ cell D S g r, wins D infer (f r) w := by
      intro w hw
      obtain ⟨hwS, hn, hr⟩ := mem_filter.mp hw
      subst r
      have z := ht w hwS
      rw [wins] at z
      exact z.resolve_left hn
    rw [splitCost]
    by_cases hg : g ∈ moves D S
    · cases k with
      | zero => simp [value]
      | succ k =>
        rw [value]
        split
        · exact Nat.zero_le _
        apply Nat.add_le_add_left
        refine le_trans (Nat.sInf_le (Finset.mem_image_of_mem _ hg)) ?_
        exact sum_le_sum fun r _ => ih r _ k (h r)
    · simp only [moves, mem_filter, mem_univ, true_and, not_forall, not_lt] at hg
      obtain ⟨r, hr⟩ := hg
      have eq : cell D S g r = S := eq_of_subset_of_card_le (filter_subset _ _) hr
      have b := ih r _ k (h r)
      rw [eq] at b
      have small := single_le_sum (f := fun i => ∑ w ∈ cell D S g i, cost D (f i) w) (fun _ _ => Nat.zero_le _) (mem_univ r)
      rw [eq] at small
      exact b.trans (small.trans (Nat.le_add_left _ _))

/-- A candidate is itself a legal query and is removed on every continuing branch. -/
lemma available (S : Finset (P n)) (h : ¬ ready D infer S) : (moves D S).Nonempty := by
  have hs : S.Nonempty := by
    by_contra he
    exact h ⟨Equiv.refl _, fun w hw => (he ⟨w, hw⟩).elim⟩
  obtain ⟨g, hg⟩ := hs
  refine ⟨g, mem_filter.mpr ⟨mem_univ _, fun r => card_lt_card ?_⟩⟩
  refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨g, hg, ?_⟩
  exact fun m => (mem_filter.mp m).2.1 (by simp [reply])

lemma attain (k : ℕ) (S : Finset (P n)) (hk : S.card ≤ k) :
    ∃ t : Policy n, (∀ w ∈ S, wins D infer t w) ∧
      value D infer k S = ∑ w ∈ S, cost D t w := by
  classical
  induction k generalizing S with
  | zero =>
    have e : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨.announce (Equiv.refl _), by simp [e], by simp [e, value]⟩
  | succ k ih =>
    rw [value]
    split
    next h =>
      obtain ⟨a, ha⟩ := h
      exact ⟨.announce a, by simpa [wins] using ha, by simp [cost]⟩
    next h =>
      let score := fun g => ∑ r, value D infer k (cell D S g r)
      have hm := Nat.sInf_mem (show (↑((moves D S).image score) : Set ℕ).Nonempty from
        (available D infer S h).image score)
      obtain ⟨g, hg, eq⟩ := mem_image.mp hm
      have sub (r) := ih (cell D S g r)
        (Nat.le_of_lt_succ (lt_of_lt_of_le ((mem_filter.mp hg).2 r) hk))
      choose f hf hc using sub
      refine ⟨.ask g f, ?_, ?_⟩
      · intro w hw
        rw [wins]
        exact or_iff_not_imp_left.mpr fun hn =>
          hf _ w (mem_filter.mpr ⟨hw, hn, rfl⟩)
      · rw [splitCost, ← eq]
        exact congrArg (S.card + ·) (sum_congr rfl fun r _ => hc r)

end OMA.P_mo_497111

open OMA.P_mo_497111 in
theorem OMA.solution : type_of% @OMA.S_mo_497111.main := by
  intro n D infer S
  refine ⟨attain D infer _ S le_rfl, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact lower D infer t S _ ht
