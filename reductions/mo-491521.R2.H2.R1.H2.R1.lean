import OMAReductions.R_mo_491521_R2_H2_R1
import Mathlib

/-!
A Hamming ball changes the center's transition count by at most twice
its radius. Therefore, if the center has too many transitions, the old
constrained ball is empty. If the center has sufficiently few, toggling
any two changing edges leaves the entire new ball admissible.

Only centers near the cutoff remain. The two hypotheses distinguish
whether the center itself meets the cutoff.
-/

open Finset OMA.S_mo_491521

namespace OMA.R_mo_491521_R2_H2_R1_H2_R1

private theorem jumps_le_dist {m : ℕ} (x y : Fin (m+1) → Fin 2) :
    jumps x ≤ jumps y + 2 * hammingDist x y := by
  classical
  let err (i : Fin (m+1)) : ℕ := if x i ≠ y i then 1 else 0
  have err_total : (∑ i, err i) = hammingDist x y := by
    simp [err, hammingDist, card_filter]
  have cast_bound : (∑ i : Fin m, err i.castSucc) ≤ hammingDist x y := by
    rw [← err_total, Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _
  have succ_bound : (∑ i : Fin m, err i.succ) ≤ hammingDist x y := by
    rw [← err_total, Fin.sum_univ_succ]
    exact Nat.le_add_left _ _
  have edge_bound (i : Fin m) :
      (if x i.castSucc ≠ x i.succ then 1 else 0) ≤
        (if y i.castSucc ≠ y i.succ then 1 else 0) + err i.castSucc + err i.succ := by
    by_cases ha : x i.castSucc = y i.castSucc
    · by_cases hb : x i.succ = y i.succ
      · simp [ha, hb, err]
      · simp [err, ha, hb]
        split <;> omega
    · simp [err, ha]
      split <;> omega
  have hs := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => edge_bound i)
  rw [sum_add_distrib, sum_add_distrib, ← OMA.R_mo_491521_R2.adjacent_sum,
    ← OMA.R_mo_491521_R2.adjacent_sum] at hs
  omega

private theorem count_bound {m : ℕ} (y : Fin (m+1) → Fin 2) (j : ℕ)
    (hj : j ≤ jumps y) :
    ∃ S : Finset (Fin m), S.card = j ∧ ∀ i ∈ S, y i.castSucc ≠ y i.succ := by
  classical
  let edges := univ.filter (fun i : Fin m => y i.castSucc ≠ y i.succ)
  have he : edges.card = jumps y := by
    rw [OMA.R_mo_491521_R2.adjacent_sum]
    simp [edges, card_filter]
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := edges) (by rwa [he] : j ≤ edges.card)
  exact ⟨S, hcard, fun i hi => (mem_filter.mp (hS hi)).2⟩

def H1 : Prop := ∀ (m k d : ℕ) (y : Fin (m+1) → Fin 2),
    k ≤ m → 2 ≤ d → 2*d+1 < m+1 → 3 < jumps y → (k%2=0 → 4 < jumps y) →
    k≠m-1 → ¬(k=2 ∧ m+1=2*(d+1) ∧ hammingDist (fun _=>0) y=d+1) →
    k < jumps y → jumps y ≤ k+2*d →
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ ∃ t : Fin (m+1) → Fin 2,
        (∀ i : Fin m, t i.castSucc ≠ t i.succ ↔ i ∈ S) ∧
          volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t i)

def H2 : Prop := ∀ (m k d : ℕ) (y : Fin (m+1) → Fin 2),
    k < m → 2 ≤ d → 2*d+1 < m+1 → 3 < jumps y → (k%2=0 → 4 < jumps y) →
    k≠m-1 → ¬(k=2 ∧ m+1=2*(d+1) ∧ hammingDist (fun _=>0) y=d+1) →
    jumps y ≤ k → k+2 < jumps y+2*d →
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ ∃ t : Fin (m+1) → Fin 2,
        (∀ i : Fin m, t i.castSucc ≠ t i.succ ↔ i ∈ S) ∧
          volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t i)


theorem main : H1 → H2 → OMA.R_mo_491521_R2_H2_R1.H2 := by
  classical
  intro outside inside m k d y hkm hd hdMid hj hp htop hbalanced
  obtain ⟨S, hS, hy⟩ := count_bound y 2 (by omega)
  obtain ⟨t, ht⟩ := OMA.R_mo_491521_R2.realize_edges S
  let shift : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
    ⟨fun x i => x i+t i, fun x i => x i-t i,
      fun x => by funext i; simp, fun x => by funext i; simp⟩
  have dist (x : Fin (m+1) → Fin 2) : hammingDist (shift x) (shift y) = hammingDist x y :=
    hammingDist_comp (x := x) (y := y) (fun i a => a+t i)
      (fun _ _ _ eq => add_right_cancel eq)
  have hshift : jumps (shift y) + 2 = jumps y := by
    have he (i : Fin m) : (i ∈ S ∧ y i.castSucc ≠ y i.succ) ↔ i ∈ S :=
      ⟨And.left, fun hi => ⟨hi, hy i hi⟩⟩
    have hs := OMA.R_mo_491521_R2.edge_cost S t y ht
    change jumps (shift y) + _ = _ at hs
    simpa [he, hS] using hs
  have enough_of_all (h : ∀ x : Fin (m+1) → Fin 2, hammingDist x y ≤ d →
      jumps (shift x) ≤ k) : volume (m+1) k d y ≤ volume (m+1) k d (shift y) := by
    unfold volume
    refine card_le_card_of_injOn shift ?_ shift.injective.injOn
    intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, h x hx'.2, (dist x).trans_le hx'.2⟩
  by_cases hfar : k+2*d < jumps y
  · refine ⟨S, by omega, by omega, hy, t, ht, ?_⟩
    change volume (m+1) k d y ≤ volume (m+1) k d (shift y)
    have empty : (univ.filter (fun x : Fin (m+1) → Fin 2 =>
        jumps x≤k ∧ hammingDist x y≤d)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_, hkx, hdx⟩ := mem_filter.mp hx
      have hb := jumps_le_dist y x
      rw [hammingDist_comm] at hb
      omega
    unfold volume
    rw [empty, card_empty]
    exact Nat.zero_le _
  by_cases hlow : jumps y+2*d ≤ k+2
  · refine ⟨S, by omega, by omega, hy, t, ht, enough_of_all ?_⟩
    intro x hx
    have hb := jumps_le_dist (shift x) (shift y)
    rw [dist] at hb
    omega
  by_cases hm : k = m
  · refine ⟨S, by omega, by omega, hy, t, ht, enough_of_all ?_⟩
    intro x _
    rw [hm, OMA.R_mo_491521_R2.adjacent_sum]
    have hc (i : Fin m) :
        (if (shift x) i.castSucc ≠ (shift x) i.succ then 1 else 0) ≤ 1 := by
      split <;> omega
    simpa using sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hc i)
  by_cases hc : k < jumps y
  · exact outside m k d y hkm hd hdMid hj hp htop hbalanced hc (by omega)
  · exact inside m k d y (by omega) hd hdMid hj hp htop hbalanced (by omega) (by omega)

end OMA.R_mo_491521_R2_H2_R1_H2_R1
