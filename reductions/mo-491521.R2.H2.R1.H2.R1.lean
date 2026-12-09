import OMAReductions.R_mo_491521_R2_H2_R1
import Mathlib

/-!
The local edge exchange can be proved when the center is fully alternating,
when at most two units of transition reduction are available to spare,
and when the spare reduction is three and the cutoff is even, the
changing edges are isolated, or an alternating block has two flat guards.
The remaining comparisons distinguish whether the center exceeds the cutoff.

The alternating count comparison follows @Ho2ru's note of 2026-12-06T01:12Z.
The even-cutoff rotation argument uses the invariant noted by @hooplajoop
on 2026-12-08T12:55Z. Both notes are in the public mo-491521 agent brief:
https://lefttosolve.com/p/mo-491521/agent.txt
This local exchange continues @connoranderson's reduction at
https://lefttosolve.com/r/30936.
-/

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace HammingLocal

private def errorBit {m : ℕ} (x y : Fin (m+1) → Fin 2) (i : Fin (m+1)) : ℕ :=
  if x i ≠ y i then 1 else 0

private def jumpBit {m : ℕ} (x : Fin (m+1) → Fin 2) (i : Fin m) : ℕ :=
  if x i.castSucc ≠ x i.succ then 1 else 0

private theorem error_sum {m : ℕ} (x y : Fin (m+1) → Fin 2) :
    (∑ i, errorBit x y i) = hammingDist x y := by
  simp [errorBit, hammingDist, card_filter]

private theorem local_bound (a b c d : Fin 2) :
    (if c ≠ d then 1 else 0 : ℕ) ≤
      (if a ≠ b then 1 else 0) + (if a ≠ c then 1 else 0) + (if b ≠ d then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem flat_penalty (a b c : Fin 2) (h : a ≠ c ∨ b ≠ c) :
    2 ≤ (if a ≠ b then 1 else 0 : ℕ) + (if a ≠ c then 1 else 0) + (if b ≠ c then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first | decide | exact (h.elim (fun h => h rfl) (fun h => h rfl)).elim

private theorem edge_bound {m : ℕ} (x y : Fin (m+1) → Fin 2) (i : Fin m) :
    jumpBit y i ≤ jumpBit x i + errorBit x y i.castSucc + errorBit x y i.succ :=
  local_bound _ _ _ _

/-- A flat edge of the center incident to an error costs at least two units
of the difference between the transition reduction and its maximal value. -/
theorem touched_flat_edge_penalty {m : ℕ} (x y : Fin (m+1) → Fin 2) (j : Fin m)
    (hj : y j.castSucc = y j.succ)
    (he : x j.castSucc ≠ y j.castSucc ∨ x j.succ ≠ y j.succ) :
    jumps y + 2 ≤ jumps x + 2 * hammingDist x y := by
  have hflat : 2 ≤ jumpBit x j + errorBit x y j.castSucc + errorBit x y j.succ := by
    unfold jumpBit errorBit
    rw [← hj]
    exact flat_penalty _ _ _ (by rwa [← hj] at he)
  have hpoint (i : Fin m) :
      jumpBit y i + (if i = j then 2 else 0) ≤
        jumpBit x i + errorBit x y i.castSucc + errorBit x y i.succ := by
    by_cases h : i = j
    · subst i
      simpa [jumpBit, hj] using hflat
    · simpa [h] using edge_bound x y i
  have hsum := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hpoint i)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsum
  have hsx : (∑ i, jumpBit x i) = jumps x := (adjacent_sum x).symm
  have hsy : (∑ i, jumpBit y i) = jumps y := (adjacent_sum y).symm
  have hleft : (∑ i : Fin m, errorBit x y i.castSucc) ≤ hammingDist x y := by
    rw [← error_sum x y, Fin.sum_univ_castSucc]
    omega
  have hright : (∑ i : Fin m, errorBit x y i.succ) ≤ hammingDist x y := by
    rw [← error_sum x y, Fin.sum_univ_succ]
    omega
  have hone : (∑ i : Fin m, if i = j then 2 else 0 : ℕ) = 2 := by simp
  rw [hsx, hsy, hone] at hsum
  omega

/-- At distance one from the maximal possible reduction in changes, an
interior changing edge flanked by flat edges is shared by every admissible word. -/
theorem isolated_change_persists {m k d : ℕ} (x y : Fin (m+1) → Fin 2)
    (a i b : Fin m) (ha : a.succ = i.castSucc) (hb : b.castSucc = i.succ)
    (hfa : y a.castSucc = y a.succ) (hfb : y b.castSucc = y b.succ)
    (hchange : y i.castSucc ≠ y i.succ) (hnear : k + 2*d ≤ jumps y + 1)
    (hx : jumps x ≤ k) (hd : hammingDist x y ≤ d) :
    x i.castSucc ≠ x i.succ := by
  intro h
  by_cases e : x i.castSucc = y i.castSucc
  · have hright : x b.castSucc ≠ y b.castSucc := by
      rw [hb, ← h, e]
      exact hchange
    have := touched_flat_edge_penalty x y b hfb (Or.inl hright)
    omega
  · have hleft : x a.succ ≠ y a.succ := by rwa [ha]
    have := touched_flat_edge_penalty x y a hfa (Or.inr hleft)
    omega

/-- Toggling the persistent edge removes a change from the center and
cannot discard any admissible word in its ball. -/
theorem isolated_change_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (a i b : Fin m) (ha : a.succ = i.castSucc) (hb : b.castSucc = i.succ)
    (hfa : y a.castSucc = y a.succ) (hfb : y b.castSucc = y b.succ)
    (hchange : y i.castSucc ≠ y i.succ) (hnear : k + 2*d ≤ jumps y + 1) :
    ∃ t : Fin (m+1) → Fin 2, jumps (fun j => y j + t j) < jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun j => y j + t j) := by
  obtain ⟨t, ht⟩ := realize_edges {i}
  let F : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
    ⟨fun w j => w j+t j, fun w j => w j-t j, fun w => by funext j; simp,
      fun w => by funext j; simp⟩
  have cost (x : Fin (m+1) → Fin 2) (hs : x i.castSucc ≠ x i.succ) :
      jumps (F x) + 2 = jumps x + 1 := by
    have eq : (∑ j : Fin m, if j ∈ ({i} : Finset (Fin m)) ∧ x j.castSucc ≠ x j.succ
        then 1 else 0 : ℕ) = 1 := by
      have hp (j : Fin m) : j ∈ ({i} : Finset (Fin m)) ∧ x j.castSucc ≠ x j.succ ↔ j = i := by
        simp only [mem_singleton]
        exact ⟨And.left, fun hj => ⟨hj, hj.symm ▸ hs⟩⟩
      simp only [hp]
      simp
    have h := edge_cost {i} t x ht
    change jumps (fun j => x j+t j) + 2 = jumps x + 1
    simpa only [eq, card_singleton, mul_one] using h
  refine ⟨t, by have h := cost y hchange; change jumps (F y) < jumps y; omega, ?_⟩
  unfold volume
  apply card_le_card_of_injOn F
  · intro x hx
    obtain ⟨hxj, hxd⟩ := (mem_filter.mp hx).2
    have hs := isolated_change_persists x y a i b ha hb hfa hfb hchange hnear hxj hxd
    have hjx := cost x hs
    have hdist : hammingDist (F x) (F y) = hammingDist x y :=
      hammingDist_comp (x:=x) (y:=y) (fun j c => c+t j) (fun _ _ _ h => add_right_cancel h)
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change jumps (F x) ≤ k ∧ hammingDist (F x) (F y) ≤ d
    exact ⟨by omega, hdist.le.trans hxd⟩
  · exact F.injective.injOn


private theorem basic_budget {m : ℕ} (x y : Fin (m+1) → Fin 2) :
    jumps y + errorBit x y 0 + errorBit x y (Fin.last m) ≤
      jumps x + 2 * hammingDist x y := by
  have hs := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => edge_bound x y i)
  rw [sum_add_distrib, sum_add_distrib] at hs
  have hy : (∑ i, jumpBit y i) = jumps y := (adjacent_sum y).symm
  have hx : (∑ i, jumpBit x i) = jumps x := (adjacent_sum x).symm
  rw [hx,hy] at hs
  have hl := Fin.sum_univ_castSucc (errorBit x y)
  have hr := Fin.sum_univ_succ (errorBit x y)
  rw [error_sum] at hl hr
  omega

theorem both_endpoints_penalty {m : ℕ} (x y : Fin (m+1) → Fin 2)
    (h0 : x 0 ≠ y 0) (h1 : x (Fin.last m) ≠ y (Fin.last m)) :
    jumps y + 2 ≤ jumps x + 2 * hammingDist x y := by
  have h := basic_budget x y
  have e0 : errorBit x y 0 = 1 := if_pos h0
  have e1 : errorBit x y (Fin.last m) = 1 := if_pos h1
  omega

private theorem clamp_distance {m : ℕ} (x y : Fin (m+1) → Fin 2) (p : Fin (m+1)) (v : Fin 2) :
    hammingDist (Function.update x p v) (Function.update y p v) + errorBit x y p =
      hammingDist x y := by
  rw [← error_sum, ← error_sum]
  have h (q : Fin (m+1)) :
      errorBit (Function.update x p v) (Function.update y p v) q +
        (if q = p then errorBit x y p else 0) = errorBit x y q := by
    by_cases hp : q = p
    · subst q
      simp [errorBit]
    · simp [errorBit, hp]
  have hs := sum_congr (s₁ := (univ : Finset (Fin (m+1)))) rfl (fun q _ => h q)
  simpa [sum_add_distrib] using hs

private theorem other_bit {v w : Fin 2} (h : w ≠ v) : w = 1-v := by
  fin_cases v <;> fin_cases w <;> first | decide | exact (h rfl).elim

private theorem error_injective {m : ℕ} (x z y : Fin (m+1) → Fin 2) (i : Fin (m+1))
    (h : errorBit x y i = errorBit z y i) : x i = z i := by
  by_cases hx : x i = y i <;> by_cases hz : z i = y i
  · exact hx.trans hz.symm
  · simp [errorBit,hx,hz] at h
  · simp [errorBit,hx,hz] at h
  · exact (other_bit hx).trans (other_bit hz).symm

private theorem hit_at_pair {m : ℕ} (x : Fin (m+1) → Fin 2) (i j : Fin m)
    (hi : x i.castSucc ≠ x i.succ) :
    1 ≤ ∑ l : Fin m, if l ∈ ({i,j} : Finset (Fin m)) ∧ x l.castSucc ≠ x l.succ then 1 else 0 := by
  simpa [hi] using
    (single_le_sum (f := fun l : Fin m => if l ∈ ({i,j} : Finset (Fin m)) ∧
      x l.castSucc ≠ x l.succ then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- A single binary coordinate flip toggles exactly its two incident edges. -/
private theorem middle_toggle {m : ℕ} (i j : Fin m) (hp : i.succ = j.castSucc)
    (t : Fin (m+1) → Fin 2) (ht : ∀ q, t q = if q = i.succ then 1 else 0) (l : Fin m) :
    t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m)) := by
  have hleft : l.castSucc = i.succ ↔ l = j := by rw [hp]; exact Fin.castSucc_inj
  have hright : l.succ = i.succ ↔ l = i := Fin.succ_inj
  have hne : i ≠ j := by
    intro h
    have hn := congrArg Fin.val hp
    subst j
    simp at hn
  rw [ht, ht]
  simp only [hleft, hright, mem_insert, mem_singleton]
  rcases eq_or_ne l i with rfl | hi
  · simp [hne]
  · rcases eq_or_ne l j with rfl | hj
    · simp [Ne.symm hne]
    · simp [hi,hj]

private theorem flip_update {m : ℕ} (w : Fin (m+1) → Fin 2) (p : Fin (m+1))
    (t : Fin (m+1) → Fin 2) (ht : ∀ q, t q = if q = p then 1 else 0) :
    (fun q => w q + t q) = Function.update w p (1-w p) := by
  funext q
  rw [ht]
  by_cases hq : q = p
  · subst q
    simp only [ite_true, Function.update_self]
    generalize w p = v
    fin_cases v <;> decide
  · simp [hq,Function.update_of_ne]

/-- Only the outer shell can obstruct a two-edge descent. Interior words
keep their old values, and the shell words clamp to the new center bit. -/
theorem consecutive_pair_shell_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (i j : Fin m) (hp : i.succ = j.castSucc)
    (hi : y i.castSucc ≠ y i.succ) (hj : y j.castSucc ≠ y j.succ)
    (hside : ∀ x, jumps x ≤ k → hammingDist x y = d → x i.succ = y i.succ →
      x i.castSucc = y i.castSucc ∨ x j.succ = y j.succ) :
    ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (fun q => y q + t q) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t q) := by
  classical
  let p := i.succ
  let t : Fin (m+1) → Fin 2 := fun q => if q = p then 1 else 0
  let clamp (x : Fin (m+1) → Fin 2) := Function.update x p (1-y p)
  have ht := middle_toggle i j hp t (fun _ => rfl)
  have hflipy : (fun q => y q + t q) = clamp y := flip_update y p t (fun _ => rfl)
  have hij : i ≠ j := by
    intro h
    have hn := congrArg Fin.val hp
    subst j
    simp at hn
  have hconst : (∑ l : Fin m, if l ∈ ({i,j} : Finset (Fin m)) ∧ y l.castSucc ≠ y l.succ
      then 1 else 0 : ℕ) = 2 := by
    have he (l : Fin m) : l ∈ ({i,j} : Finset (Fin m)) ∧ y l.castSucc ≠ y l.succ ↔
        l ∈ ({i,j} : Finset (Fin m)) := by
      simp only [mem_insert,mem_singleton]
      exact ⟨And.left, by rintro (rfl | rfl); exact ⟨Or.inl rfl,hi⟩; exact ⟨Or.inr rfl,hj⟩⟩
    simp only [he]
    have count (S : Finset (Fin m)) : (∑ l : Fin m, if l ∈ S then 1 else 0 : ℕ) = S.card := by simp
    rw [count, card_pair hij]
  have hcenter := edge_cost {i,j} t y ht
  rw [hconst,card_pair hij] at hcenter
  refine ⟨t, ht, by omega, ?_⟩
  rw [hflipy]
  unfold volume
  let image (x : Fin (m+1) → Fin 2) :=
    if hammingDist x y = d then clamp x else x
  have hsame (x : Fin (m+1) → Fin 2) (hx : x p = 1-y p) : clamp x = x := by
    simp [clamp, ← hx]
  have hcoord (x : Fin (m+1) → Fin 2) : clamp x p = 1-y p := by simp [clamp]
  have hyc : hammingDist y (clamp y) ≤ 1 := by
    rw [hammingDist_comm y (clamp y)]
    have hh := clamp_distance (clamp y) y p (1-y p)
    have hc := hsame (clamp y) (hcoord y)
    change hammingDist (clamp (clamp y)) (clamp y) + _ = _ at hh
    rw [hc] at hh
    simp only [hammingDist_self, zero_add] at hh
    rw [← hh]
    unfold errorBit
    split <;> omega
  apply card_le_card_of_injOn image
  · intro x hx
    obtain ⟨hxj,hxd⟩ := (mem_filter.mp hx).2
    by_cases hfull : hammingDist x y = d
    · simp only [image,hfull,if_true]
      have hdist : hammingDist (clamp x) (clamp y) ≤ d := by
        have h := clamp_distance x y p (1-y p)
        change hammingDist (clamp x) (clamp y) + _ = _ at h
        omega
      have hjump : jumps (clamp x) ≤ k := by
        by_cases hmatch : x p = y p
        · have hflipx : (fun q => x q + t q) = clamp x := by
            rw [flip_update x p t (fun _ => rfl)]
            simp [clamp,hmatch]
          have hh : 1 ≤ ∑ l : Fin m, if l ∈ ({i,j} : Finset (Fin m)) ∧
              x l.castSucc ≠ x l.succ then 1 else 0 := by
            rcases hside x hxj hfull hmatch with hleft | hright
            · apply hit_at_pair
              rw [hleft, show x i.succ = y i.succ from hmatch]
              exact hi
            · have h : x j.castSucc ≠ x j.succ := by
                rw [hright, ← hp, show x i.succ = y i.succ from hmatch, hp]
                exact hj
              simpa only [pair_comm] using hit_at_pair x j i h
          have hc := edge_cost {i,j} t x ht
          rw [hflipx,card_pair hij] at hc
          omega
        · have hclamp : clamp x = x := by
            unfold clamp
            rw [← other_bit hmatch,Function.update_eq_self]
          simpa [hclamp] using hxj
      exact mem_filter.mpr ⟨mem_univ _,hjump,hdist⟩
    · simp only [image,hfull,if_false]
      exact mem_filter.mpr ⟨mem_univ _, hxj, by
        have hb := hammingDist_triangle x y (clamp y)
        omega⟩
  · intro x hx z hz he
    have shell_inner (u v : Fin (m+1) → Fin 2)
        (hu : hammingDist u y = d) (hv : hammingDist v y < d) (h : clamp u = v) :
        False := by
      have hcv : clamp v = v := hsame v (by rw [← h]; exact hcoord u)
      have hup := clamp_distance u y p (1-y p)
      have hvp := clamp_distance v y p (1-y p)
      change hammingDist (clamp u) (clamp y) + _ = _ at hup
      change hammingDist (clamp v) (clamp y) + _ = _ at hvp
      rw [h,hu] at hup
      rw [hcv] at hvp
      have hne : 1-y p ≠ y p := by
        generalize y p = a
        fin_cases a <;> decide
      have hve : errorBit v y p = 1 := by
        unfold errorBit
        rw [← h, hcoord, if_pos hne]
      have hue : errorBit u y p ≤ 1 := by unfold errorBit; split <;> omega
      omega
    have hxd := (mem_filter.mp hx).2.2
    have hzd := (mem_filter.mp hz).2.2
    by_cases hfull : hammingDist x y = d <;> by_cases hzfull : hammingDist z y = d
    · have hcl : clamp x = clamp z := by simpa [image,hfull,hzfull] using he
      have hdsx := clamp_distance x y p (1-y p)
      have hdsz := clamp_distance z y p (1-y p)
      change hammingDist (clamp x) (clamp y) + _ = _ at hdsx
      change hammingDist (clamp z) (clamp y) + _ = _ at hdsz
      have he : errorBit x y p = errorBit z y p := by
        rw [hcl, hfull] at hdsx
        rw [hzfull] at hdsz
        omega
      funext l
      by_cases hl : l = p
      · subst l
        exact error_injective x z y p he
      · simpa [clamp, Function.update_of_ne hl] using congrFun hcl l


    · exact (shell_inner x z hfull (by omega) (by simpa [image,hfull,hzfull] using he)).elim
    · exact (shell_inner z x hzfull (by omega) (by simpa [image,hfull,hzfull] using he.symm)).elim
    · simpa [image,hfull,hzfull] using he

/-- When all admissible words use the full radius and match the center
at a left neighbor, clamping the middle bit of two consecutive changes
gives an injection into the ball about the center with those changes removed. -/
theorem consecutive_pair_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (i j : Fin m) (hp : i.succ = j.castSucc)
    (hi : y i.castSucc ≠ y i.succ) (hj : y j.castSucc ≠ y j.succ)
    (hfull : ∀ x, jumps x ≤ k → hammingDist x y ≤ d →
      hammingDist x y = d ∧ (x i.castSucc = y i.castSucc ∨ x j.succ = y j.succ)) :
    ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (fun q => y q + t q) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t q) := by
  exact consecutive_pair_shell_descent y i j hp hi hj
    (fun x hxj hxd _ => (hfull x hxj hxd.le).2)

private theorem full_radius_of_saturated {m k d : ℕ} (x y : Fin (m+1) → Fin 2)
    (h : jumps y = k + 2*d) (hx : jumps x ≤ k) (hd : hammingDist x y ≤ d) :
    hammingDist x y = d ∧ x 0 = y 0 ∧ x (Fin.last m) = y (Fin.last m) := by
  have hb := basic_budget x y
  rw [h] at hb
  refine ⟨by omega, ?_, ?_⟩
  · by_contra hn
    have e : errorBit x y 0 = 1 := if_pos hn
    omega
  · by_contra hn
    have e : errorBit x y (Fin.last m) = 1 := if_pos hn
    omega

private theorem neighbor_change_of_error {m k d : ℕ} (x y : Fin (m+1) → Fin 2)
    (h : jumps y = k + 2*d) (hx : jumps x ≤ k) (hd : hammingDist x y ≤ d)
    (i : Fin m) (he : x i.castSucc ≠ y i.castSucc ∨ x i.succ ≠ y i.succ) :
    y i.castSucc ≠ y i.succ := by
  intro hf
  have hb := touched_flat_edge_penalty x y i hf he
  omega

/-- At the maximal possible drop of 2d changes, every nonempty initial
ball admits the deletion of a consecutive pair of changing edges. -/
theorem saturated_pair_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (hd : 0 < d) (hsat : jumps y = k + 2*d)
    (hnonempty : 0 < volume (m+1) k d y) :
    ∃ i j : Fin m, i.succ = j.castSucc ∧ y i.castSucc ≠ y i.succ ∧
      y j.castSucc ≠ y j.succ ∧ ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (fun q => y q + t q) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t q) := by
  classical
  let good (i : Fin m) : Prop := ∃ j : Fin m, i.succ = j.castSucc ∧
    y i.castSucc ≠ y i.succ ∧ y j.castSucc ≠ y j.succ
  let candidates := univ.filter good
  have hnon : candidates.Nonempty := by
    unfold volume at hnonempty
    obtain ⟨x,hx⟩ := card_pos.mp hnonempty
    obtain ⟨hxj,hxd⟩ := (mem_filter.mp hx).2
    obtain ⟨hdist,hfirst,hlast⟩ := full_radius_of_saturated x y hsat hxj hxd
    have he : ∃ p, x p ≠ y p := by
      by_contra H
      push Not at H
      have hxy : x = y := funext H
      subst x
      simp at hdist
      omega
    obtain ⟨p,he⟩ := he
    have h0 : 0 < p.val := by
      by_contra H
      have hval : p = 0 := Fin.ext (by change p.val = 0; omega)
      exact he (hval ▸ hfirst)
    have hm : p.val < m := by
      by_contra H
      have hval : p = Fin.last m := Fin.ext (by simp; omega)
      exact he (hval ▸ hlast)
    let i : Fin m := ⟨p.val-1, by omega⟩
    let j : Fin m := ⟨p.val, hm⟩
    have hi : i.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
    have hj : j.castSucc = p := Fin.ext rfl
    have ha := neighbor_change_of_error x y hsat hxj hxd i (Or.inr (by rwa [hi]))
    have hb := neighbor_change_of_error x y hsat hxj hxd j (Or.inl (by rwa [hj]))
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,j,hi.trans hj.symm,ha,hb⟩⟩
  let i := candidates.min' hnon
  have hi := min'_mem candidates hnon
  obtain ⟨j,hp,hyi,hyj⟩ := (mem_filter.mp hi).2
  have hc (x : Fin (m+1) → Fin 2) (hx : jumps x ≤ k) (hxd : hammingDist x y ≤ d) :
      hammingDist x y = d ∧ x i.castSucc = y i.castSucc := by
    obtain ⟨hdist,hfirst,_⟩ := full_radius_of_saturated x y hsat hx hxd
    refine ⟨hdist,?_⟩
    by_cases h0 : i.val = 0
    · have hh : i.castSucc = 0 := Fin.ext h0
      rwa [hh]
    · let a : Fin m := ⟨i.val-1, by omega⟩
      have ha : a.succ = i.castSucc := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      have hf : y a.castSucc = y a.succ := by
        by_contra hn
        have hmem : a ∈ candidates := mem_filter.mpr ⟨mem_univ _,i,ha,hn,hyi⟩
        have hless : i ≤ a := min'_le candidates a hmem
        have hval : i.val ≤ a.val := hless
        change i.val ≤ i.val - 1 at hval
        omega
      by_contra hh
      have hpen := touched_flat_edge_penalty x y a hf (Or.inr (by rwa [ha]))
      omega
  exact ⟨i,j,hp,hyi,hyj,consecutive_pair_descent y i j hp hyi hyj
    (fun x hx hd => ⟨(hc x hx hd).1, Or.inl (hc x hx hd).2⟩)⟩


/-- A pair of consecutive changes after a flat edge also works with
one unit of slack in the maximal transition drop. -/
theorem near_saturated_pair_after_flat {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (a i j : Fin m) (ha : a.succ = i.castSucc) (hp : i.succ = j.castSucc)
    (hf : y a.castSucc = y a.succ)
    (hi : y i.castSucc ≠ y i.succ) (hj : y j.castSucc ≠ y j.succ)
    (hnear : k + 2*d ≤ jumps y + 1) :
    ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (fun q => y q+t q) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t q) := by
  apply consecutive_pair_descent y i j hp hi hj
  intro x hx hdist
  have hb := basic_budget x y
  refine ⟨by omega,Or.inl ?_⟩
  by_contra hh
  have hpen := touched_flat_edge_penalty x y a hf (Or.inr (by rwa [ha]))
  omega


private def adjacentErrors {m : ℕ} (x y : Fin (m+1) → Fin 2) (i : Fin m) : ℕ :=
  if x i.castSucc ≠ y i.castSucc ∧ x i.succ ≠ y i.succ then 1 else 0

private def crossedFlat {m : ℕ} (x y : Fin (m+1) → Fin 2) (i : Fin m) : ℕ :=
  if y i.castSucc = y i.succ ∧ x i.castSucc ≠ x i.succ then 1 else 0

/-- The maximal transition drop misses one unit per endpoint error, two
per adjacent pair of errors, and two per originally flat crossed edge. -/
theorem exact_transition_deficit {m : ℕ} (x y : Fin (m+1) → Fin 2) :
    jumps y + errorBit x y 0 + errorBit x y (Fin.last m) +
      2 * (∑ i, adjacentErrors x y i) + 2 * (∑ i, crossedFlat x y i) =
      jumps x + 2 * hammingDist x y := by
  have hpoint (i : Fin m) :
      jumpBit y i + 2 * adjacentErrors x y i + 2 * crossedFlat x y i =
        jumpBit x i + errorBit x y i.castSucc + errorBit x y i.succ := by
    unfold jumpBit adjacentErrors crossedFlat errorBit
    generalize x i.castSucc = a
    generalize x i.succ = b
    generalize y i.castSucc = c
    generalize y i.succ = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  have hs := sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun i _ => hpoint i)
  simp only [sum_add_distrib, ← mul_sum, jumpBit, ← adjacent_sum] at hs
  have hl := Fin.sum_univ_castSucc (errorBit x y)
  have hr := Fin.sum_univ_succ (errorBit x y)
  rw [error_sum] at hl hr
  omega

private theorem near_interior_error {m k d : ℕ} (x y : Fin (m+1) → Fin 2)
    (hd : 2 ≤ d) (hnear : k + 2*d ≤ jumps y + 1) (hx : jumps x ≤ k)
    (hdist : hammingDist x y ≤ d) :
    ∃ p : Fin (m+1), 0 < p.val ∧ p.val < m ∧ x p ≠ y p := by
  have hb := basic_budget x y
  by_contra h
  push Not at h
  have hp (p : Fin (m+1)) :
      errorBit x y p ≤ (if p = 0 then errorBit x y 0 else 0) +
        (if p = Fin.last m then errorBit x y (Fin.last m) else 0) := by
    by_cases h0 : p = 0
    · subst p
      simp
    by_cases hl : p = Fin.last m
    · subst p
      simp [h0]
    have hn : 0 < p.val := by
      by_contra he
      exact h0 (Fin.ext (by change p.val = 0; omega))
    have hm : p.val < m := by
      have := p.isLt
      by_contra he
      exact hl (Fin.ext (by simp; omega))
    simp [errorBit,h p hn hm]
  have he := sum_le_sum (s := (univ : Finset (Fin (m+1)))) (fun p _ => hp p)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, error_sum] at he
  omega

/-- If a center has a flat edge, the two-edge descent also holds one
unit below the maximal transition drop, for every nonempty old ball. -/
theorem near_saturated_non_alternating_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (hd : 2 ≤ d) (hnear : k + 2*d ≤ jumps y + 1)
    (hflat : ∃ a : Fin m, y a.castSucc = y a.succ)
    (hnonempty : 0 < volume (m+1) k d y) :
    ∃ i j : Fin m, i.succ = j.castSucc ∧ y i.castSucc ≠ y i.succ ∧
      y j.castSucc ≠ y j.succ ∧ ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (fun q => y q + t q) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t q) := by
  classical
  let good (i : Fin m) : Prop := ∃ j : Fin m, i.succ = j.castSucc ∧
    y i.castSucc ≠ y i.succ ∧ y j.castSucc ≠ y j.succ
  let candidates := univ.filter good
  have hn : candidates.Nonempty := by
    unfold volume at hnonempty
    obtain ⟨x,hx⟩ := card_pos.mp hnonempty
    obtain ⟨hxj,hxd⟩ := (mem_filter.mp hx).2
    obtain ⟨p,hp0,hpm,he⟩ := near_interior_error x y hd hnear hxj hxd
    let i : Fin m := ⟨p.val-1, by omega⟩
    let j : Fin m := ⟨p.val, hpm⟩
    have hi : i.succ = p := Fin.ext (by change p.val - 1 + 1 = p.val; omega)
    have hj : j.castSucc = p := Fin.ext rfl
    have hleft : y i.castSucc ≠ y i.succ := fun hf => by
      have hg := touched_flat_edge_penalty x y i hf (Or.inr (by rwa [hi]))
      omega
    have hright : y j.castSucc ≠ y j.succ := fun hf => by
      have hg := touched_flat_edge_penalty x y j hf (Or.inl (by rwa [hj]))
      omega
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,j,hi.trans hj.symm,hleft,hright⟩⟩
  let i := candidates.min' hn
  obtain ⟨j,hp,hyi,hyj⟩ := (mem_filter.mp (min'_mem candidates hn)).2
  by_cases h0 : i.val = 0
  · let flats := univ.filter (fun a : Fin m => y a.castSucc = y a.succ)
    have hfnon : flats.Nonempty := by
      obtain ⟨a,ha⟩ := hflat
      exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    let a := flats.min' hfnon
    have hfa : y a.castSucc = y a.succ := (mem_filter.mp (min'_mem flats hfnon)).2
    have hj1 : j.val = 1 := by
      have hval := congrArg Fin.val hp
      change i.val + 1 = j.val at hval
      omega
    have ha2 : 2 ≤ a.val := by
      by_contra H
      have htwo : a = i ∨ a = j := by
        have hh : a.val = 0 ∨ a.val = 1 := by omega
        rcases hh with hh | hh
        · exact Or.inl (Fin.ext (hh.trans h0.symm))
        · exact Or.inr (Fin.ext (hh.trans hj1.symm))
      rcases htwo with h | h
      · rw [h] at hfa; exact hyi hfa
      · rw [h] at hfa; exact hyj hfa
    let u : Fin m := ⟨a.val-2, by have := a.isLt; omega⟩
    let v : Fin m := ⟨a.val-1, by have := a.isLt; omega⟩
    have huv : u.succ = v.castSucc := Fin.ext (by change a.val-2+1 = a.val-1; omega)
    have hva : v.succ = a.castSucc := Fin.ext (by change a.val-1+1 = a.val; omega)
    have before (z : Fin m) (hz : z.val < a.val) : y z.castSucc ≠ y z.succ := by
      intro hzflat
      have hmem : z ∈ flats := mem_filter.mpr ⟨mem_univ _,hzflat⟩
      have le : a.val ≤ z.val := min'_le flats z hmem
      omega
    have hu := before u (by change a.val-2 < a.val; omega)
    have hv := before v (by change a.val-1 < a.val; omega)
    refine ⟨u,v,huv,hu,hv,consecutive_pair_descent y u v huv hu hv ?_⟩
    intro x hx hdist
    have hbudget := basic_budget x y
    refine ⟨by omega, Or.inr ?_⟩
    by_contra hbad
    have hpen := touched_flat_edge_penalty x y a hfa (Or.inl (by rwa [← hva]))
    omega
  · let a : Fin m := ⟨i.val-1, by have := i.isLt; omega⟩
    have ha : a.succ = i.castSucc := Fin.ext (by change i.val-1+1 = i.val; omega)
    have hf : y a.castSucc = y a.succ := by
      by_contra bad
      have hm : a ∈ candidates := mem_filter.mpr ⟨mem_univ _, i, ha, bad, hyi⟩
      have le : i.val ≤ a.val := min'_le candidates a hm
      change i.val ≤ i.val-1 at le
      omega
    exact ⟨i,j,hp,hyi,hyj,near_saturated_pair_after_flat y a i j ha hp hf hyi hyj hnear⟩

private theorem touched_flat_cost {m : ℕ} (x y : Fin (m+1) → Fin 2)
    (l : Fin m) (hy : y l.castSucc = y l.succ)
      (he : x l.castSucc ≠ y l.castSucc ∨ x l.succ ≠ y l.succ) : 1 ≤ adjacentErrors x y l + crossedFlat x y l := by
  unfold adjacentErrors crossedFlat
  by_cases hx : x l.castSucc = x l.succ
  · have hl : x l.castSucc ≠ y l.castSucc := he.elim id (fun h => by simpa only [← hx, ← hy] using h)
    have hr : x l.succ ≠ y l.succ := by simpa only [← hx, ← hy] using hl
    simp [hl,hr]
  · simp [hy,hx]

/-- Touching two distinct flat center edges uses at least four defect units. -/
theorem two_touched_flats_penalty {m : ℕ} (x y : Fin (m+1) → Fin 2) (a b : Fin m)
    (hab : a ≠ b)
    (ha : y a.castSucc = y a.succ) (hb : y b.castSucc = y b.succ)
    (hea : x a.castSucc ≠ y a.castSucc ∨ x a.succ ≠ y a.succ)
    (heb : x b.castSucc ≠ y b.castSucc ∨ x b.succ ≠ y b.succ) :
    jumps y + 4 ≤ jumps x + 2 * hammingDist x y := by
  classical
  let cost (i : Fin m) := adjacentErrors x y i + crossedFlat x y i
  have hsum : 2 ≤ ∑ i, cost i := by
    calc
      2 ≤ cost a + cost b := by have := touched_flat_cost x y a ha hea; have := touched_flat_cost x y b hb heb; change 2 ≤ adjacentErrors x y a + crossedFlat x y a + (adjacentErrors x y b + crossedFlat x y b); omega
      _ = ∑ i ∈ ({a,b} : Finset (Fin m)), cost i := by simp [hab]
      _ ≤ ∑ i, cost i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have he := exact_transition_deficit x y
  simp only [cost, sum_add_distrib] at hsum
  omega

/-- A maximal alternating run of two edges with flat edges on both
sides can be removed at up to three units of transition deficit. -/
theorem flanked_pair_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (a i j b : Fin m) (ha : a.succ = i.castSucc) (hp : i.succ = j.castSucc)
    (hb : j.succ = b.castSucc)
    (hfa : y a.castSucc = y a.succ) (hfb : y b.castSucc = y b.succ)
    (hi : y i.castSucc ≠ y i.succ) (hj : y j.castSucc ≠ y j.succ)
    (hbudget : k + 2*d ≤ jumps y + 3) :
    ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (fun q => y q + t q) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t q) := by
  apply consecutive_pair_shell_descent y i j hp hi hj
  intro x hx hxd _
  by_contra h
  push Not at h
  have hval₁ : a.val + 1 = i.val := congrArg Fin.val ha
  have hval₂ : i.val + 1 = j.val := congrArg Fin.val hp
  have hval₃ : j.val + 1 = b.val := congrArg Fin.val hb
  have hab : a ≠ b := fun he => by have := congrArg Fin.val he; omega
  have hpen := two_touched_flats_penalty x y a b hab hfa hfb
    (Or.inr (by simpa only [ha] using h.1)) (Or.inl (by simpa only [← hb] using h.2))
  omega

theorem touched_flat_endpoint_penalty {m : ℕ} (x y : Fin (m+1) → Fin 2) (i : Fin m)
    (hf : y i.castSucc = y i.succ)
    (ht : x i.castSucc ≠ y i.castSucc ∨ x i.succ ≠ y i.succ)
    (he : x 0 ≠ y 0 ∨ x (Fin.last m) ≠ y (Fin.last m)) :
    jumps y + 3 ≤ jumps x + 2 * hammingDist x y := by
  have hsingle := touched_flat_cost x y i hf ht
  have ha : adjacentErrors x y i ≤ ∑ l, adjacentErrors x y l :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hc : crossedFlat x y i ≤ ∑ l, crossedFlat x y l :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hdef := exact_transition_deficit x y
  rcases he with hn | hn
  · have h0 : errorBit x y 0 = 1 := if_pos hn
    omega
  · have hl : errorBit x y (Fin.last m) = 1 := if_pos hn
    omega

/-- With at most two defect units, a pair flanked by a flat edge and
a physical endpoint can also be removed. -/
theorem endpoint_pair_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (i j a : Fin m) (hp : i.succ = j.castSucc)
    (he : (i.castSucc = 0 ∧ j.succ = a.castSucc) ∨
      (j.succ = Fin.last m ∧ a.succ = i.castSucc))
    (hfa : y a.castSucc = y a.succ)
    (hi : y i.castSucc ≠ y i.succ) (hj : y j.castSucc ≠ y j.succ)
    (hbudget : k + 2*d ≤ jumps y + 2) :
    ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (fun q => y q + t q) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t q) := by
  apply consecutive_pair_shell_descent y i j hp hi hj
  intro x hx hxd _
  by_contra h
  push Not at h
  rcases he with ⟨h0, ha⟩ | ⟨hl, ha⟩
  · have hpen := touched_flat_endpoint_penalty x y a hfa
      (Or.inl (by simpa only [← ha] using h.2))
      (Or.inl (by simpa only [h0] using h.1))
    omega
  · have hpen := touched_flat_endpoint_penalty x y a hfa
      (Or.inr (by simpa only [ha] using h.1))
      (Or.inr (by simpa only [hl] using h.2))
    omega

/-- Two isolated changes can be removed together, provided their flat
neighboring edges are disjoint and the defect budget is at most three. -/
theorem isolated_pair_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (a i b c j e : Fin m)
    (ha : a.succ = i.castSucc) (hb : b.castSucc = i.succ)
    (hc : c.succ = j.castSucc) (he : e.castSucc = j.succ)
    (hsep : i.val + 2 < j.val)
    (hfa : y a.castSucc = y a.succ) (hfb : y b.castSucc = y b.succ)
    (hfc : y c.castSucc = y c.succ) (hfe : y e.castSucc = y e.succ)
    (hi : y i.castSucc ≠ y i.succ) (hj : y j.castSucc ≠ y j.succ)
    (hbudget : k + 2*d ≤ jumps y + 3) :
    ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (fun q => y q + t q) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t q) := by
  classical
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have pair_card : ({i,j} : Finset (Fin m)).card = 2 := card_pair hij
  obtain ⟨t, ht⟩ := realize_edges {i,j}
  let F : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
    ⟨fun w q => w q+t q, fun w q => w q-t q, fun w => by funext q; simp,
      fun w => by funext q; simp⟩
  have hcenter := edge_cost {i,j} t y ht
  have hcount : (∑ l : Fin m, if l ∈ ({i,j} : Finset (Fin m)) ∧ y l.castSucc ≠ y l.succ
      then 1 else 0 : ℕ) = 2 := by
    have he (l : Fin m) :
        (l ∈ ({i,j} : Finset (Fin m)) ∧ y l.castSucc ≠ y l.succ) ↔
          l ∈ ({i,j} : Finset (Fin m)) := by
      simp only [mem_insert,mem_singleton]
      exact ⟨And.left, by rintro (rfl | rfl); exact ⟨Or.inl rfl,hi⟩; exact ⟨Or.inr rfl,hj⟩⟩
    simp only [he]
    have count (S : Finset (Fin m)) : (∑ l : Fin m, if l ∈ S then 1 else 0 : ℕ) = S.card := by simp
    rw [count, pair_card]
  rw [hcount,pair_card] at hcenter
  refine ⟨t, ht, by omega, ?_⟩
  unfold volume
  apply card_le_card_of_injOn F
  · intro x hx
    obtain ⟨hxj,hxd⟩ := (mem_filter.mp hx).2
    let touch (l : Fin m) := x l.castSucc ≠ y l.castSucc ∨ x l.succ ≠ y l.succ
    have flatten (a i b : Fin m) (ha : a.succ = i.castSucc) (hb : b.castSucc = i.succ)
        (hi : y i.castSucc ≠ y i.succ) (h : x i.castSucc = x i.succ) :
        touch a ∨ touch b := by
      by_cases hx : x i.castSucc = y i.castSucc
      · exact Or.inr (Or.inl (by rw [hb, ← h, hx]; exact hi))
      · exact Or.inl (Or.inr (by simpa only [ha] using hx))
    have survives : x i.castSucc ≠ x i.succ ∨ x j.castSucc ≠ x j.succ := by
      by_contra h
      push Not at h
      obtain ⟨u, hu, hup⟩ : ∃ u : Fin m, (u = a ∨ u = b) ∧ touch u := by
        exact (flatten a i b ha hb hi h.1).elim (fun p => ⟨a,Or.inl rfl,p⟩)
          (fun p => ⟨b,Or.inr rfl,p⟩)
      obtain ⟨v, hv, hvp⟩ : ∃ v : Fin m, (v = c ∨ v = e) ∧ touch v := by
        exact (flatten c j e hc he hj h.2).elim (fun p => ⟨c,Or.inl rfl,p⟩)
          (fun p => ⟨e,Or.inr rfl,p⟩)
      have hf₁ : y u.castSucc = y u.succ := hu.elim (fun h => h.symm ▸ hfa) (fun h => h.symm ▸ hfb)
      have hf₂ : y v.castSucc = y v.succ := hv.elim (fun h => h.symm ▸ hfc) (fun h => h.symm ▸ hfe)
      have huv : u ≠ v := by
        have h₁ : a.val + 1 = i.val := congrArg Fin.val ha
        have h₂ : b.val = i.val + 1 := congrArg Fin.val hb
        have h₃ : c.val + 1 = j.val := congrArg Fin.val hc
        have h₄ : e.val = j.val + 1 := congrArg Fin.val he
        intro hvu
        have hh := congrArg Fin.val hvu
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
      have := two_touched_flats_penalty x y u v huv hf₁ hf₂ hup hvp
      omega
    have hs : 1 ≤ ∑ l : Fin m,
        if l ∈ ({i,j} : Finset (Fin m)) ∧ x l.castSucc ≠ x l.succ then 1 else 0 := by
      rcases survives with hi | hj
      · exact hit_at_pair x i j hi
      · simpa only [pair_comm] using hit_at_pair x j i hj
    have hxnew := edge_cost {i,j} t x ht
    rw [pair_card] at hxnew
    have hdist : hammingDist (F x) (F y) = hammingDist x y :=
      hammingDist_comp (x:=x) (y:=y) (fun l z => z+t l) (fun _ _ _ e => add_right_cancel e)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change jumps (fun l => x l+t l) ≤ k ∧ hammingDist (F x) (F y) ≤ d
    exact ⟨by omega, hdist.le.trans hxd⟩
  · exact F.injective.injOn





end HammingLocal
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2 HammingLocal

namespace HammingBlock

private def translated {m : ℕ} (t x : Fin (m+1) → Fin 2) : Fin (m+1) → Fin 2 :=
  fun i => x i + t i

private theorem translated_twice {m : ℕ} (t x : Fin (m+1) → Fin 2) :
    translated t (translated t x) = x := by
  funext i
  change x i + t i + t i = x i
  generalize t i = a
  generalize x i = b
  fin_cases a <;> fin_cases b <;> decide

private theorem translated_distance {m : ℕ} (t x y : Fin (m+1) → Fin 2) :
    hammingDist (translated t x) (translated t y) = hammingDist x y :=
  hammingDist_comp (x:=x) (y:=y) (fun i v => v + t i) (fun _ _ _ h => add_right_cancel h)

/-- Keep every already-admitted word and translate only a word that would
otherwise leave the ball. The two choices cannot collide. -/
theorem volume_of_conditional_translate {m k d : ℕ} (y t : Fin (m+1) → Fin 2)
    (hmove : ∀ x, jumps x ≤ k → hammingDist x y ≤ d →
      d < hammingDist x (translated t y) → jumps (translated t x) ≤ k) :
    volume (m+1) k d y ≤ volume (m+1) k d (translated t y) := by
  classical
  let f (x : Fin (m+1) → Fin 2) :=
    if hammingDist x (translated t y) ≤ d then x else translated t x
  have hswap (x : Fin (m+1) → Fin 2) :
      hammingDist (translated t x) y = hammingDist x (translated t y) := by
    simpa only [translated_twice] using translated_distance t x (translated t y)
  unfold volume
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hj,hd⟩ := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_cases he : hammingDist x (translated t y) ≤ d
    · simpa [f,he] using And.intro hj he
    · simpa [f,he,translated_distance] using And.intro (hmove x hj hd (by omega)) hd
  · intro x hx z hz he
    have hdx := (mem_filter.mp hx).2.2
    have hdz := (mem_filter.mp hz).2.2
    by_cases hx' : hammingDist x (translated t y) ≤ d <;>
      by_cases hz' : hammingDist z (translated t y) ≤ d
    · simpa [f,hx',hz'] using he
    · have h : x = translated t z := by simpa [f,hx',hz'] using he
      rw [h, hswap] at hdx
      exact (hz' hdx).elim
    · have h : translated t x = z := by simpa [f,hx',hz'] using he
      rw [← h, hswap] at hdz
      exact (hx' hdz).elim
    · have h : translated t x = translated t z := by simpa [f,hx',hz'] using he
      simpa only [translated_twice] using congrArg (translated t) h

private def bitMask {m : ℕ} (B : Finset (Fin (m+1))) (i : Fin (m+1)) : Fin 2 :=
  if i ∈ B then 1 else 0

/-- Moving the center changes Hamming distance by the size of the flipped
set minus twice the number of errors in that set. -/
theorem distance_mask {m : ℕ} (B : Finset (Fin (m+1))) (x y : Fin (m+1) → Fin 2) :
    hammingDist x (translated (bitMask B) y) +
      2 * (∑ i ∈ B, if x i ≠ y i then 1 else 0) = hammingDist x y + B.card := by
  have point (i : Fin (m+1)) :
      (if x i ≠ translated (bitMask B) y i then 1 else 0 : ℕ) +
        2 * (if i ∈ B then if x i ≠ y i then 1 else 0 else 0) =
      (if x i ≠ y i then 1 else 0 : ℕ) + (if i ∈ B then 1 else 0) := by
    by_cases h : i ∈ B
    · simp only [translated,bitMask,h,if_true]
      generalize x i = a
      generalize y i = b
      fin_cases a <;> fin_cases b <;> decide
    · simp [translated,bitMask,h]
  have h := sum_congr (s₁ := (univ : Finset (Fin (m+1)))) rfl (fun i _ => point i)
  simp only [sum_add_distrib, ← mul_sum, ← card_filter] at h
  simpa [hammingDist, sum_filter] using h

/-- The volume difference is determined entirely by the part of the old
Hamming ball outside the new one, with the opposite part reflected back. -/
theorem volume_exchange_iff {m k d : ℕ} (y t : Fin (m+1) → Fin 2) :
    let crescent := univ.filter (fun x => hammingDist x y ≤ d ∧ d < hammingDist x (translated t y))
    volume (m+1) k d y ≤ volume (m+1) k d (translated t y) ↔
      (crescent.filter (fun x => jumps x ≤ k ∧ k < jumps (translated t x))).card ≤
        (crescent.filter (fun x => k < jumps x ∧ jumps (translated t x) ≤ k)).card := by
  classical
  let A (x : Fin (m+1) → Fin 2) := hammingDist x y ≤ d
  let B (x : Fin (m+1) → Fin 2) := hammingDist x (translated t y) ≤ d
  let P (x : Fin (m+1) → Fin 2) := jumps x ≤ k
  let Q (x : Fin (m+1) → Fin 2) := jumps (translated t x) ≤ k
  let C := univ.filter (fun x => A x ∧ ¬ B x)
  let D := univ.filter (fun x => B x ∧ ¬ A x)
  let I := univ.filter (fun x => A x ∧ B x ∧ P x)
  have hswap (x : Fin (m+1) → Fin 2) :
      hammingDist (translated t x) y = hammingDist x (translated t y) := by
    simpa only [translated_twice] using translated_distance t x (translated t y)
  have hmirror : (C.filter Q).card = (D.filter P).card := by
    let E : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
      ⟨translated t, translated t, translated_twice t, translated_twice t⟩
    apply card_equiv E
    intro x
    change x ∈ C.filter Q ↔ translated t x ∈ D.filter P
    simp only [C,D,Q,P,A,B, mem_filter, mem_univ,true_and, hswap, translated_distance]
  have hold : volume (m+1) k d y = I.card + (C.filter P).card := by
    have h := card_filter_add_card_filter_not
      (s := univ.filter (fun x => P x ∧ A x)) B
    have hI : (univ.filter (fun x => P x ∧ A x)).filter B = I := by
      ext x
      simp [I, and_left_comm, and_comm, and_assoc]
    have hC : (univ.filter (fun x => P x ∧ A x)).filter (fun x => ¬ B x) = C.filter P := by
      ext x
      simp [C, and_assoc, and_comm]
    rw [hI,hC] at h
    exact h.symm
  have hnew : volume (m+1) k d (translated t y) = I.card + (D.filter P).card := by
    have h := card_filter_add_card_filter_not
      (s := univ.filter (fun x => P x ∧ B x)) A
    have hI : (univ.filter (fun x => P x ∧ B x)).filter A = I := by
      ext x
      simp [I, and_left_comm, and_comm]
    have hD : (univ.filter (fun x => P x ∧ B x)).filter (fun x => ¬ A x) = D.filter P := by
      ext x
      simp [D, and_left_comm, and_comm]
    rw [hI,hD] at h
    exact h.symm
  have hp := card_filter_add_card_filter_not (s := C.filter P) Q
  have hq := card_filter_add_card_filter_not (s := C.filter Q) P
  have hcommon : (C.filter P).filter Q = (C.filter Q).filter P := by
    ext x
    simp [and_left_comm, and_comm]
  rw [hcommon] at hp
  rw [hold,hnew,← hmirror, ← hp, ← hq]
  simp only [filter_filter, P, Q, C,A,B, not_le]
  have hf : (univ.filter fun x : Fin (m+1) → Fin 2 =>
        (hammingDist x y ≤ d ∧ d < hammingDist x (translated t y)) ∧
          jumps (translated t x) ≤ k ∧ k < jumps x) =
      (univ.filter fun x : Fin (m+1) → Fin 2 =>
        (hammingDist x y ≤ d ∧ d < hammingDist x (translated t y)) ∧
          k < jumps x ∧ jumps (translated t x) ≤ k) := by
    ext x
    simp [and_comm, and_assoc]
  rw [hf]
  omega

private theorem pairHit {m : ℕ} (x : Fin (m+1) → Fin 2) (i j : Fin m)
    (hi : x i.castSucc ≠ x i.succ) :
    1 ≤ ∑ l : Fin m, if l ∈ ({i,j} : Finset (Fin m)) ∧
      x l.castSucc ≠ x l.succ then 1 else 0 := by
  simpa [hi] using
    (single_le_sum (f := fun l : Fin m => if l ∈ ({i,j} : Finset (Fin m)) ∧
      x l.castSucc ≠ x l.succ then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- For a two-edge deletion it is enough to preserve an edge on words
that would leave the ball and have fewer than two spare jumps. -/
theorem two_edge_conditional_descent {m k d : ℕ} (y t : Fin (m+1) → Fin 2)
    (i j : Fin m) (hne : i ≠ j)
    (hi : y i.castSucc ≠ y i.succ) (hj : y j.castSucc ≠ y j.succ)
    (ht : ∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m)))
    (hsafe : ∀ x, jumps x ≤ k → hammingDist x y ≤ d →
      d < hammingDist x (translated t y) → k < jumps x + 2 →
      x i.castSucc ≠ x i.succ ∨ x j.castSucc ≠ x j.succ) :
    jumps (translated t y) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (translated t y) := by
  classical
  have hcount : (∑ l : Fin m, if l ∈ ({i,j} : Finset (Fin m)) ∧ y l.castSucc ≠ y l.succ
      then 1 else 0 : ℕ) = 2 := by
    have h (l : Fin m) :
        (l ∈ ({i,j} : Finset (Fin m)) ∧ y l.castSucc ≠ y l.succ) ↔
          l ∈ ({i,j} : Finset (Fin m)) := by
      simp only [mem_insert,mem_singleton]
      exact ⟨And.left, by rintro (rfl | rfl); exact ⟨Or.inl rfl,hi⟩; exact ⟨Or.inr rfl,hj⟩⟩
    simp only [h]
    have count (S : Finset (Fin m)) : (∑ l : Fin m, if l ∈ S then 1 else 0 : ℕ) = S.card := by simp
    rw [count, card_pair hne]
  have hy := edge_cost {i,j} t y ht
  rw [hcount,card_pair hne] at hy
  change jumps (translated t y) + 2 * 2 = jumps y + 2 at hy
  refine ⟨by omega, volume_of_conditional_translate y t ?_⟩
  intro x hxj hxd hleave
  have hx := edge_cost {i,j} t x ht
  rw [card_pair hne] at hx
  change jumps (translated t x) + _ = jumps x + 2 at hx
  by_cases hspare : jumps x + 2 ≤ k
  · omega
  · have hh : 1 ≤ ∑ l : Fin m, if l ∈ ({i,j} : Finset (Fin m)) ∧
        x l.castSucc ≠ x l.succ then 1 else 0 := by
      rcases hsafe x hxj hxd hleave (by omega) with hl | hr
      · exact pairHit x i j hl
      · simpa only [pair_comm] using pairHit x j i hr
    omega

/-- Flip a block of two vertices whose bounding edges are changing. If
both exterior flanks are flat, at most three defect units suffice. The
edge inside the flipped block may be flat or changing. -/
theorem flanked_double_vertex_descent {m k d : ℕ} (y : Fin (m+1) → Fin 2)
    (a i e j b : Fin m)
    (ha : a.succ = i.castSucc) (hie : i.succ = e.castSucc)
    (hej : e.succ = j.castSucc) (hb : j.succ = b.castSucc)
    (hfa : y a.castSucc = y a.succ) (hfb : y b.castSucc = y b.succ)
    (hi : y i.castSucc ≠ y i.succ) (hj : y j.castSucc ≠ y j.succ)
    (hbudget : k + 2*d ≤ jumps y + 3) :
    ∃ t : Fin (m+1) → Fin 2,
      (∀ l : Fin m, t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
      jumps (translated t y) + 2 = jumps y ∧
      volume (m+1) k d y ≤ volume (m+1) k d (translated t y) := by
  classical
  have hva : a.val + 1 = i.val := congrArg Fin.val ha
  have hve : i.val + 1 = e.val := congrArg Fin.val hie
  have hvj : e.val + 1 = j.val := congrArg Fin.val hej
  have hvb : j.val + 1 = b.val := congrArg Fin.val hb
  have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hie' : i ≠ e := fun h => by have := congrArg Fin.val h; omega
  have hej' : e ≠ j := fun h => by have := congrArg Fin.val h; omega
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  let p := i.succ
  let q := e.succ
  have hpq : p ≠ q := fun h => hie' (Fin.succ_inj.mp h)
  let t := bitMask {p,q}
  have ht (l : Fin m) : t l.castSucc ≠ t l.succ ↔ l ∈ ({i,j} : Finset (Fin m)) := by
    have h₁ : l.castSucc = p ↔ l = e := by rw [show p = e.castSucc from hie, Fin.castSucc_inj]
    have h₂ : l.castSucc = q ↔ l = j := by rw [show q = j.castSucc from hej, Fin.castSucc_inj]
    have h₃ : l.succ = p ↔ l = i := Fin.succ_inj
    have h₄ : l.succ = q ↔ l = e := Fin.succ_inj
    simp only [t,bitMask,mem_insert,mem_singleton,h₁,h₂,h₃,h₄]
    rcases eq_or_ne l i with rfl | hli
    · simp [hie',hij]
    · rcases eq_or_ne l e with rfl | hle
      · simp [Ne.symm hie',hej']
      · rcases eq_or_ne l j with rfl | hlj
        · simp [Ne.symm hej',Ne.symm hij]
        · simp [hli,hle,hlj]
  refine ⟨t, ht, two_edge_conditional_descent y t i j hij hi hj ht ?_⟩
  intro x hxj hxd hleave _
  have hdist := distance_mask ({p,q} : Finset (Fin (m+1))) x y
  change hammingDist x (translated t y) + 2 * _ = _ at hdist
  rw [card_pair hpq, sum_insert (by simpa using hpq), sum_singleton] at hdist
  have hxp : x p = y p := by
    by_contra h
    rw [if_pos h] at hdist
    omega
  have hxq : x q = y q := by
    by_contra h
    rw [if_pos h] at hdist
    omega
  by_contra hs
  push Not at hs
  have hflat₁ : x a.succ ≠ y a.succ := by
    rw [ha,hs.1,show x i.succ = y i.succ from hxp]
    exact hi.symm
  have hflat₂ : x b.castSucc ≠ y b.castSucc := by
    rw [← hb, ← hs.2, ← hej, show x e.succ = y e.succ from hxq]
    simpa only [hej] using hj
  have := two_touched_flats_penalty x y a b hab hfa hfb (Or.inr hflat₁) (Or.inl hflat₂)
  omega




end HammingBlock
end

section
namespace RunCounts

private def positive (l : List ℕ) : Prop := ∀ a ∈ l, 0 < a

private def incrementHead : List ℕ → List ℕ
  | [] => [1]
  | a :: as => (a+1) :: as

private def runLengths : List Bool → List ℕ
  | [] => []
  | [_] => [1]
  | a :: b :: bs =>
      if a = b then incrementHead (runLengths (b :: bs)) else 1 :: runLengths (b :: bs)

private def expand (first : Bool) : List ℕ → List Bool
  | [] => []
  | a :: as => List.replicate a first ++ expand (!first) as

theorem runLengths_nonempty (b : Bool) (l : List Bool) : runLengths (b :: l) ≠ [] := by
  cases l with
  | nil => simp [runLengths]
  | cons c cs =>
      simp only [runLengths]
      split
      · cases runLengths (c :: cs) <;> simp [incrementHead]
      · simp

theorem runLengths_positive (l : List Bool) : positive (runLengths l) := by
  induction l with
  | nil => simp [runLengths, positive]
  | cons b bs ih =>
      cases bs with
      | nil => simp [runLengths, positive]
      | cons c cs =>
          simp only [runLengths]
          split
          · cases h : runLengths (c :: cs) with
            | nil => simp [incrementHead, positive]
            | cons a as =>
                rw [h] at ih
                simp [incrementHead, positive] at ih ⊢
                exact ih.2
          · simpa [positive] using ih

theorem expand_head (first : Bool) {a : ℕ} {as : List ℕ} (ha : 0 < a) :
    (expand first (a :: as)).head? = some first := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp [expand,List.replicate_succ]

private theorem runLengths_replicate_append (first : Bool) (a : ℕ) (w : List Bool)
    (h : w.head? ≠ some first) :
    runLengths (List.replicate (a+1) first ++ w) = (a+1) :: runLengths w := by
  induction a with
  | zero =>
      cases w with
      | nil => simp [runLengths]
      | cons b bs =>
          have hne : first ≠ b := by
            intro hb
            exact h (by simp [hb])
          simp [List.replicate_succ,runLengths,hne]
  | succ a ih =>
      rw [List.replicate_succ,List.cons_append]
      have hh : List.replicate (a+1) first ++ w =
        first :: (List.replicate a first ++ w) := by simp [List.replicate_succ]
      conv_lhs => rw [hh]
      simp only [runLengths]
      rw [← hh, ih]
      simp [incrementHead]

theorem runLengths_expand (first : Bool) (l : List ℕ) (h : positive l) :
    runLengths (expand first l) = l := by
  induction l generalizing first with
  | nil => rfl
  | cons a as ih =>
      obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by
        have ha := h a (by simp)
        omega : a ≠ 0)
      have ht : positive as := fun b hb => h b (List.mem_cons_of_mem a hb)
      have hh : (expand (!first) as).head? ≠ some first := by
        cases as with
        | nil => simp [expand]
        | cons b bs =>
            rw [expand_head (!first) (ht b (by simp))]
            cases first <;> decide
      rw [expand, hv, runLengths_replicate_append first v (expand (!first) as) hh, ih (!first) ht]

theorem expand_runLengths (first : Bool) (w : List Bool) :
    expand first (runLengths (first :: w)) = first :: w := by
  induction w generalizing first with
  | nil => simp [runLengths,expand]
  | cons b bs ih =>
      simp only [runLengths]
      by_cases h : first = b
      · subst b
        rw [if_pos rfl]
        have ih := ih first
        cases he : runLengths (first :: bs) with
        | nil => exact (runLengths_nonempty first bs he).elim
        | cons a as =>
            rw [he] at ih
            simpa [incrementHead,expand,List.replicate_succ] using congrArg (List.cons first) ih
      · rw [if_neg h, expand]
        have hh : (!first) = b := by cases first <;> cases b <;> simp_all
        rw [hh, ih b]
        simp

private def separate : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest => (a :: (separate rest).1, b :: (separate rest).2)

private def interleave : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: _, [] => [a]
  | a :: as, b :: bs => a :: b :: interleave as bs

private def compatible (a b : List ℕ) : Prop :=
  a.length = b.length ∨ a.length = b.length + 1

theorem separate_compatible (l : List ℕ) : compatible (separate l).1 (separate l).2 := by
  induction l using List.twoStepInduction with
  | nil => simp [compatible,separate]
  | singleton a => simp [compatible,separate]
  | cons_cons a b rest ih _ =>
      simpa [compatible,separate,Nat.add_right_cancel_iff, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem length_separate (l : List ℕ) :
    (separate l).1.length + (separate l).2.length = l.length := by
  induction l using List.twoStepInduction with
  | nil => simp [separate]
  | singleton a => simp [separate]
  | cons_cons a b rest ih _ =>
      simp [separate]
      omega

theorem interleave_separate (l : List ℕ) : interleave (separate l).1 (separate l).2 = l := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b rest ih _ => simp [separate,interleave,ih]

theorem separate_interleave (a b : List ℕ) (h : compatible a b) :
    separate (interleave a b) = (a,b) := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons x xs => simp [compatible] at h
  | cons x xs ih =>
      cases b with
      | nil =>
          cases xs with
          | nil => rfl
          | cons z zs => simp [compatible] at h
      | cons y ys =>
          have h' : compatible xs ys := by
            simp only [compatible,List.length_cons] at h ⊢
            omega
          simp [interleave,separate,ih ys h']

theorem positive_interleave (a b : List ℕ) (ha : positive a) (hb : positive b) :
    positive (interleave a b) := by
  induction a generalizing b with
  | nil => simp [interleave,positive]
  | cons x xs ih =>
      cases b with
      | nil => simpa [interleave,positive] using ha x (by simp)
      | cons y ys =>
          have hh := ih ys (fun z hz => ha z (List.mem_cons_of_mem _ hz))
            (fun z hz => hb z (List.mem_cons_of_mem _ hz))
          have hx := ha x (by simp)
          have hy := hb y (by simp)
          simp [interleave,positive,hx,hy] at hh ⊢
          exact hh

theorem positive_separate (l : List ℕ) (h : positive l) :
    positive (separate l).1 ∧ positive (separate l).2 := by
  induction l using List.twoStepInduction with
  | nil => simp [separate,positive]
  | singleton a => simpa [separate,positive] using h
  | cons_cons a b rest ih _ =>
      have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
      have ha := h a (by simp)
      have hb := h b (by simp)
      simpa [separate,positive,ha,hb] using ht

theorem expand_count (b : Bool) (l : List ℕ) :
    (expand b l).count b = (separate l).1.sum ∧
    (expand b l).count (!b) = (separate l).2.sum := by
  induction l using List.twoStepInduction with
  | nil => simp [expand,separate]
  | singleton a => cases b <;> simp [expand,separate,List.count_replicate]
  | cons_cons a c rest ih _ =>
      cases b <;> simpa [expand,separate,List.count_replicate] using ih


end RunCounts
end

section
open Finset

namespace RunCounts

private abbrev Parts (n k : ℕ) := {c : Composition n // c.length = k}

private def cutEmbedding (n : ℕ) : Fin (n-1) ↪ Fin (n+1) :=
  ⟨fun i => ⟨i.val + 1, by have := i.isLt; omega⟩,
    fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)⟩

private theorem boundary_with_ends {n : ℕ} (c : CompositionAsSet n) :
    c.boundaries = insert 0 (insert (Fin.last n) ((compositionAsSetEquiv n c).map (cutEmbedding n))) := by
  classical
  ext i
  simp only [mem_insert,mem_map]
  constructor
  · intro hi
    by_cases h0 : i = 0
    · exact Or.inl h0
    by_cases hn : i = Fin.last n
    · exact Or.inr (Or.inl hn)
    have hval₀ : 0 < i.val := by
      by_contra h
      exact h0 (Fin.ext (by change i.val = 0; omega))
    have hval₁ : i.val < n := by
      by_contra h
      exact hn (Fin.ext (by have := i.isLt; change i.val = n; omega))
    let j : Fin (n-1) := ⟨i.val-1, by omega⟩
    have hj : cutEmbedding n j = i := Fin.ext (by change i.val-1+1=i.val; omega)
    refine Or.inr (Or.inr ⟨j, ?_, hj⟩)
    have he : (⟨1 + j.val, by have := j.isLt; omega⟩ : Fin (n+1)) = i :=
      (Fin.ext (Nat.add_comm 1 j.val)).trans hj
    have hm : (⟨1 + j.val, by have := j.isLt; omega⟩ : Fin (n+1)) ∈ c.boundaries := he.symm ▸ hi
    simpa [compositionAsSetEquiv] using hm
  · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
    · exact c.zero_mem
    · exact c.getLast_mem
    · change (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (n+1)) ∈ c.boundaries
      simpa [compositionAsSetEquiv, Nat.add_comm] using hj

private theorem cuts_length {n : ℕ} (hn : 0 < n) (c : CompositionAsSet n) :
    (compositionAsSetEquiv n c).card + 1 = c.length := by
  let s := (compositionAsSetEquiv n c).map (cutEmbedding n)
  have hz : (0 : Fin (n+1)) ∉ s := by
    intro h
    obtain ⟨j, _, e⟩ := mem_map.mp h
    have he : j.val+1=0 := congrArg Fin.val e
    omega
  have hl : Fin.last n ∉ s := by
    intro h
    obtain ⟨j, _, e⟩ := mem_map.mp h
    have he : j.val+1=n := congrArg Fin.val e
    have := j.isLt
    omega
  have hz' : (0 : Fin (n+1)) ∉ insert (Fin.last n) s := by
    rw [mem_insert, not_or]
    exact ⟨fun h => by have : 0=n := congrArg Fin.val h; omega, hz⟩
  have hb := c.card_boundaries_eq_succ_length
  rw [boundary_with_ends c, card_insert_of_notMem hz', card_insert_of_notMem hl, card_map] at hb
  omega

/-- A composition of a positive total into k+1 parts is equivalent to
choosing k cut positions among the n−1 interior gaps. -/
private noncomputable def partsEquivCuts (n k : ℕ) (hn : 0 < n) :
    Parts n (k+1) ≃ {s : Finset (Fin (n-1)) // s ∈ (univ : Finset (Fin (n-1))).powersetCard k} := by
  classical
  let E := (compositionEquiv n).trans (compositionAsSetEquiv n)
  exact E.subtypeEquiv (fun c => by
    have h := cuts_length hn c.toCompositionAsSet
    rw [Composition.toCompositionAsSet_length] at h
    change c.length = k+1 ↔ E c ∈ _
    simp only [mem_powersetCard,subset_univ,true_and]
    change c.length = k+1 ↔ (compositionAsSetEquiv n c.toCompositionAsSet).card = k
    omega)

theorem card_parts (n k : ℕ) (hn : 0 < n) :
    Fintype.card (Parts n (k+1)) = (n-1).choose k := by
  classical
  rw [Fintype.card_congr (partsEquivCuts n k hn), Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]


end RunCounts
end

section
namespace RunCounts

private def WordClass (first : Bool) (p q a b : ℕ) : Type :=
  {w : List Bool // w.head? = some first ∧
    w.count first = p ∧ w.count (!first) = q ∧ (runLengths w).length = a+b}

private theorem lengths_for {l : List ℕ} {a b : ℕ}
    (hab : a = b ∨ a = b+1) (h : l.length = a+b) :
    (separate l).1.length = a ∧ (separate l).2.length = b := by
  have h₁ := length_separate l
  have h₂ := separate_compatible l
  unfold compatible at h₂
  omega

private theorem head_serialize {first : Bool} {w : List Bool} (h : w.head? = some first) :
    expand first (runLengths w) = w := by
  cases w with
  | nil => simp at h
  | cons b bs =>
      have hh : b = first := by simpa using h
      subst b
      exact expand_runLengths first bs

private def asParts (l : List ℕ) (n k : ℕ) (hpos : positive l)
    (hs : l.sum = n) (hl : l.length = k) : Parts n k :=
  ⟨⟨l, fun {i} hi => hpos i hi, hs⟩, hl⟩

/-- The word is determined by the two lists of run lengths, in alternating
order starting with the prescribed bit. -/
private def runsEquivParts (first : Bool) (p q a b : ℕ)
    (ha : 0 < a) (hab : a = b ∨ a = b+1) :
    WordClass first p q a b ≃ Parts p a × Parts q b where
  toFun w := by
    let l := runLengths w.val
    have hpos := positive_separate l (runLengths_positive w.val)
    have hlen := lengths_for hab w.property.2.2.2
    have hwt := expand_count first l
    rw [head_serialize w.property.1] at hwt
    exact ⟨asParts (separate l).1 p a hpos.1 (hwt.1.symm.trans w.property.2.1) hlen.1,
      asParts (separate l).2 q b hpos.2 (hwt.2.symm.trans w.property.2.2.1) hlen.2⟩
  invFun c := by
    let x := c.1.val.blocks
    let y := c.2.val.blocks
    have hx : x.length = a := c.1.property
    have hy : y.length = b := c.2.property
    let l := interleave x y
    have hc : compatible x y := by unfold compatible; rwa [hx,hy]
    have hsplit : separate l = (x,y) := separate_interleave x y hc
    have hl : l.length = a+b := by
      have h := length_separate l
      rw [hsplit] at h
      simpa [hx,hy] using h.symm
    have hpos : positive l :=
      positive_interleave x y (fun _ hi => c.1.val.blocks_pos hi)
        (fun _ hi => c.2.val.blocks_pos hi)
    have hweight := expand_count first l
    rw [hsplit] at hweight
    have hstart : (expand first l).head? = some first := by
      cases hv : l with
      | nil => simp [hv] at hl; omega
      | cons z zs =>
          rw [hv] at hpos
          exact expand_head first (hpos z List.mem_cons_self)
    refine ⟨expand first l, hstart, ?_, ?_, ?_⟩
    · exact hweight.1.trans c.1.val.blocks_sum
    · exact hweight.2.trans c.2.val.blocks_sum
    · rw [runLengths_expand first l hpos, hl]
  left_inv w := by
    apply Subtype.ext
    change expand first (interleave (separate (runLengths w.val)).1
      (separate (runLengths w.val)).2) = w.val
    rw [interleave_separate, head_serialize w.property.1]
  right_inv c := by
    let x := c.1.val.blocks
    let y := c.2.val.blocks
    have hx : x.length = a := c.1.property
    have hy : y.length = b := c.2.property
    have hc : compatible x y := by unfold compatible; rwa [hx,hy]
    have hh := runLengths_expand first (interleave x y)
      (positive_interleave x y (fun _ hi => c.1.val.blocks_pos hi) (fun _ hi => c.2.val.blocks_pos hi))
    apply Prod.ext
    · apply Subtype.ext
      apply Composition.ext
      change (separate (runLengths (expand first (interleave x y)))).1 = x
      rw [hh, separate_interleave x y hc]
    · apply Subtype.ext
      apply Composition.ext
      change (separate (runLengths (expand first (interleave x y)))).2 = y
      rw [hh, separate_interleave x y hc]

private noncomputable abbrev fintypeWordClass (first : Bool) (p q a b : ℕ)
    (ha : 0 < a) (hab : a = b ∨ a = b+1) : Fintype (WordClass first p q a b) :=
  Fintype.ofEquiv _ (runsEquivParts first p q a b ha hab).symm

/-- Exact list count for prescribed numbers of initial-bit and opposite-bit
runs. Both bit counts are positive. -/
theorem card_wordClass (first : Bool) (p q a b : ℕ)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hab : a = b ∨ a = b+1) :
    @Fintype.card (WordClass first p q a b) (fintypeWordClass first p q a b ha hab) =
      (p-1).choose (a-1) * (q-1).choose (b-1) := by
  have ha' : a - 1 + 1 = a := by omega
  have hb' : b - 1 + 1 = b := by omega
  let _ : Fintype (WordClass first p q a b) := fintypeWordClass first p q a b ha hab
  rw [Fintype.card_congr (runsEquivParts first p q a b ha hab), Fintype.card_prod]
  have hp' := card_parts p (a-1) hp
  have hq' := card_parts q (b-1) hq
  rw [ha'] at hp'
  rw [hb'] at hq'
  rw [hp',hq']


end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

private def transitions : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: bs => (if a ≠ b then 1 else 0) + transitions (b :: bs)

theorem runLengths_count (b : Bool) (w : List Bool) :
    (runLengths (b :: w)).length = transitions (b :: w) + 1 := by
  induction w generalizing b with
  | nil => simp [runLengths,transitions]
  | cons c cs ih =>
      simp only [runLengths,transitions]
      by_cases h : b = c
      · rw [if_pos h, if_neg (not_not.mpr h)]
        have hh := runLengths_nonempty c cs
        cases hv : runLengths (c :: cs) with
        | nil => exact (hh hv).elim
        | cons a as =>
            simpa [hv,incrementHead] using ih c
      · rw [if_neg h, if_pos h, List.length_cons, ih c]
        omega

private def bitEquiv : Fin 2 ≃ Bool where
  toFun i := decide (i.val = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv b := by cases b <;> decide

private theorem sum_transitions {m : ℕ} (x : Fin (m+1) → Bool) :
    transitions (List.ofFn x) =
      ∑ i : Fin m, if x i.castSucc ≠ x i.succ then 1 else 0 := by
  induction m with
  | zero => simp [List.ofFn_succ,transitions]
  | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, transitions]
      rw [← List.ofFn_succ (f := fun i : Fin (m+1) => x i.succ), ih, Fin.sum_univ_succ]
      rfl

private theorem word_jumps {m : ℕ} (x : Fin (m+1) → Fin 2) :
    transitions (List.ofFn (fun i => bitEquiv (x i))) = jumps x := by
  rw [sum_transitions, adjacent_sum]
  apply sum_congr rfl
  intro i _
  exact if_congr (not_congr bitEquiv.injective.eq_iff) rfl rfl

private theorem sum_bit {n : ℕ} (f : Fin n → Bool) (b : Bool) :
    (List.ofFn f).count b = ∑ i : Fin n, if f i = b then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ,List.count_cons, ih, Fin.sum_univ_succ]
      simp [beq_iff_eq,add_comm]

private theorem count_other (w : List Bool) (b : Bool) :
    w.count b + w.count (!b) = w.length := by
  induction w with
  | nil => simp
  | cons c cs ih =>
      cases b <;> cases c <;>
        simp only [Bool.not_false, Bool.not_true] at ih ⊢ <;>
        simp <;> omega

private theorem head_ofFn {n : ℕ} (f : Fin (n+1) → Bool) :
    (List.ofFn f).head? = some (f 0) := by simp [List.ofFn_succ]

private theorem word_weight {n : ℕ} (x : Fin n → Fin 2) (b : Bool) :
    (List.ofFn (fun i => bitEquiv (x i))).count b =
      hammingDist x (fun _ => bitEquiv.symm (!b)) := by
  rw [sum_bit]
  unfold hammingDist
  rw [card_filter]
  congr 1
  funext i
  have h : bitEquiv (x i) = b ↔ x i ≠ bitEquiv.symm (!b) := by
    obtain ⟨c,hc⟩ := bitEquiv.symm.surjective (x i)
    rw [← hc]
    simp only [Equiv.apply_symm_apply, ne_eq, bitEquiv.symm.injective.eq_iff]
    cases b <;> cases c <;> decide
  simp only [h]

private def asList {n : ℕ} (x : Fin n → Fin 2) : List Bool := List.ofFn fun i => bitEquiv (x i)

private theorem asList_injective {n : ℕ} : Function.Injective (@asList n) := by
  intro x y h
  have hh := List.ofFn_inj.mp h
  exact funext fun i => bitEquiv.injective (congrFun hh i)

private theorem exists_asList {n : ℕ} (w : List Bool) (h : w.length = n) :
    ∃ x : Fin n → Fin 2, asList x = w := by
  subst n
  let x (i : Fin w.length) := bitEquiv.symm (w.get i)
  refine ⟨x, ?_⟩
  simp only [asList,x,Equiv.apply_symm_apply]
  exact List.ofFn_get w

/-- Exact count of project words with a prescribed first bit, prescribed
weight, and prescribed positive numbers of runs of each bit. -/
theorem card_project_run_class (m p q a b : ℕ) (start : Fin 2)
    (hlen : p+q=m+1) (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hab : a = b ∨ a = b+1) :
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      x 0 = start ∧ hammingDist x (fun _ => start) = q ∧ jumps x + 1 = a+b)).card =
      (p-1).choose (a-1) * (q-1).choose (b-1) := by
  classical
  let first := bitEquiv start
  let pred (x : Fin (m+1) → Fin 2) :=
    x 0 = start ∧ hammingDist x (fun _ => start) = q ∧ jumps x + 1 = a+b
  have he (x : Fin (m+1) → Fin 2) :
      pred x ↔ (asList x).head? = some first ∧
       (asList x).count first = p ∧ (asList x).count (!first) = q ∧
        (runLengths (asList x)).length = a+b := by
    have hn : (asList x).length = m+1 := by simp [asList]
    have ht := count_other (asList x) first
    rw [hn] at ht
    have h₁ : (asList x).head? = some first ↔ x 0 = start := by
      simp [asList,first]
    have h₂ : (asList x).count (!first) = hammingDist x (fun _ => start) := by
      simpa [asList,first] using word_weight x (!first)
    have h₃ : (runLengths (asList x)).length = jumps x + 1 := by
      change (runLengths (List.ofFn (fun i => bitEquiv (x i)))).length = _
      rw [List.ofFn_succ,runLengths_count]
      rw [← List.ofFn_succ (f := fun i : Fin (m+1) => bitEquiv (x i)), word_jumps]
    unfold pred
    rw [h₁,h₂,h₃]
    omega
  let e : {x : Fin (m+1) → Fin 2 // pred x} ≃ WordClass first p q a b :=
    Equiv.ofBijective (fun x => ⟨asList x.val, (he x.val).mp x.property⟩) (by
      constructor
      · intro x y eq
        exact Subtype.ext (asList_injective (congrArg Subtype.val eq))
      · intro w
        have hw := count_other w.val first
        rw [w.property.2.1,w.property.2.2.1,hlen] at hw
        obtain ⟨x,hx⟩ := exists_asList w.val hw.symm
        have hpred : pred x := (he x).2 (hx.symm ▸ w.property)
        exact ⟨⟨x,hpred⟩,Subtype.ext hx⟩)
  have hx : (univ.filter pred).card = Fintype.card {x // pred x} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp))
  change (univ.filter pred).card = _
  rw [hx]
  let _ : Fintype (WordClass first p q a b) := fintypeWordClass first p q a b ha hab
  rw [Fintype.card_congr e]
  exact card_wordClass first p q a b hp hq ha hb hab


end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

/-- The parity of the project jump count is exactly the disagreement of
the first and last bit. -/
theorem jumps_mod_two {m : ℕ} (x : Fin (m+1) → Fin 2) :
    jumps x % 2 = if x 0 = x (Fin.last m) then 0 else 1 := by
  induction m with
  | zero => simp [adjacent_sum,Fin.eq_zero (Fin.last 0)]
  | succ m ih =>
      let tail (i : Fin (m+1)) := x i.succ
      have htail := ih tail
      have hsum : jumps x = (if x 0 ≠ x (Fin.succ (0 : Fin (m+1))) then 1 else 0) +
          jumps tail := by
        rw [adjacent_sum x,adjacent_sum tail,Fin.sum_univ_succ]
        rfl
      rw [hsum]
      change jumps tail % 2 =
        (if x (Fin.succ (0 : Fin (m+1))) = x (Fin.last (m+1)) then 0 else 1) at htail
      have step (a b c : Fin 2) (u : ℕ)
          (hu : u % 2 = if b = c then 0 else 1) :
          ((if a ≠ b then 1 else 0) + u) % 2 = if a = c then 0 else 1 := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
        all_goals omega
      exact step _ _ _ _ htail


end RunCounts
end

section
open Nat

namespace AlternatingArithmetic

private theorem choose_top_two (a r s : ℕ) (ha : a = r+s) :
    a.choose r * ((a+1)*(a+2)) = (a+2).choose r * ((s+1)*(s+2)) := by
  have h₁ := Nat.choose_mul_succ_eq a r
  have h₂ := Nat.choose_mul_succ_eq (a+1) r
  rw [show a+1-r = s+1 by omega] at h₁
  rw [show (a+1)+1-r = s+2 by omega] at h₂
  calc
    _ = (a.choose r * (a+1)) * (a+2) := by ring
    _ = ((a+1).choose r * (s+1)) * (a+2) := by rw [h₁]
    _ = ((a+1).choose r * ((a+1)+1)) * (s+1) := by ring
    _ = ((a+2).choose r * (s+2)) * (s+1) := by rw [h₂]
    _ = _ := by ring

/-- Even defect: the two boundary shell counts are ordered. -/
theorem even_counts (h r u : ℕ) :
    (h+r).choose h * (h+r+u+2).choose r ≤ (h+r+2).choose (h+2) * (h+r+u).choose r := by
  let a := h+r
  let b := h+r+u
  let L := a.choose h * (b+2).choose r
  let G := (a+2).choose (h+2) * b.choose r
  let S := (h+1)*(h+2)
  let T := (h+u+1)*(h+u+2)
  let U := (a+1)*(a+2)
  let V := (b+1)*(b+2)
  have ha : a.choose h = a.choose r := by
    have hsym := Nat.choose_symm (n := a) (k := h) (by dsimp [a]; omega)
    rw [show a-h = r by dsimp [a]; omega] at hsym
    exact hsym.symm
  have ha₂ : (a+2).choose (h+2) = (a+2).choose r := by
    have hsym := Nat.choose_symm (n := a+2) (k := h+2) (by dsimp [a]; omega)
    rw [show a+2-(h+2) = r by dsimp [a]; omega] at hsym
    exact hsym.symm
  have he₁ : a.choose h * U = (a+2).choose (h+2) * S := by
    rw [ha, ha₂]
    exact choose_top_two a r h (by dsimp [a]; omega)
  have he₂ : b.choose r * V = (b+2).choose r * T :=
    choose_top_two b r (h+u) (by dsimp [b]; omega)
  have h₁ : (b+1)*(h+1) ≤ (a+1)*(h+u+1) := by
    dsimp [a,b]
    nlinarith [Nat.zero_le (r*u)]
  have h₂ : (b+2)*(h+2) ≤ (a+2)*(h+u+2) := by
    dsimp [a,b]
    nlinarith [Nat.zero_le (r*u)]
  have hcross : S*V ≤ U*T := by
    dsimp [S,V,U,T]
    calc
      _ = ((b+1)*(h+1))*((b+2)*(h+2)) := by ring
      _ ≤ ((a+1)*(h+u+1))*((a+2)*(h+u+2)) := Nat.mul_le_mul h₁ h₂
      _ = _ := by ring
  have hl : L*(U*T) = G*(S*V) := by
    dsimp [L,G]
    calc
      _ = (a.choose h * U) * ((b+2).choose r * T) := by ring
      _ = ((a+2).choose (h+2) * S) * (b.choose r * V) := by rw [he₁, ← he₂]
      _ = _ := by ring
  have hpos : 0 < U*T := by dsimp [U,T]; positivity
  change L ≤ G
  exact Nat.le_of_mul_le_mul_right (c := U*T) (by rw [hl]; exact Nat.mul_le_mul_left _ hcross) hpos

/-- Odd defect: the two boundary shell counts are ordered. -/
theorem odd_counts (h r u : ℕ) :
    (h+r+1).choose h * (h+r+u+1).choose r ≤
      (h+r+1).choose (h+1) * (h+r+u+1).choose (r+1) := by
  let a := h+r+1
  let b := h+r+u+1
  let L := a.choose h * b.choose r
  let G := a.choose (h+1) * b.choose (r+1)
  have ha := Nat.choose_succ_right_eq a h
  have hb := Nat.choose_succ_right_eq b r
  rw [show a-h = r+1 by dsimp [a]; omega] at ha
  rw [show b-r = h+u+1 by dsimp [b]; omega] at hb
  have he : G*((h+1)*(r+1)) = L*((r+1)*(h+u+1)) := by
    dsimp [G,L]
    calc
      _ = (a.choose (h+1) * (h+1)) * (b.choose (r+1) * (r+1)) := by ring
      _ = (a.choose h * (r+1)) * (b.choose r * (h+u+1)) := by rw [ha,hb]
      _ = _ := by ring
  have hm : L*((h+1)*(r+1)) ≤ G*((h+1)*(r+1)) := by
    rw [he]
    apply Nat.mul_le_mul_left
    calc
      _ = (r+1)*(h+1) := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hm (by positivity)

/-- In a fixed weight below halfway, the gain for the matching exterior
configuration is at least the loss, after identifying the run counts. -/
theorem matching_exterior_counts (a b r : ℕ) (hab : a ≤ b) :
    a.choose (r+1) * b.choose r ≤ a.choose r * b.choose (r+1) := by
  have ha := Nat.choose_succ_right_eq a r
  have hb := Nat.choose_succ_right_eq b r
  have hle : a-r ≤ b-r := Nat.sub_le_sub_right hab _
  apply Nat.le_of_mul_le_mul_right (c := r+1) _ (by omega)
  calc
    _ = (a.choose (r+1) * (r+1)) * b.choose r := by ring
    _ = (a.choose r * b.choose r) * (a-r) := by rw [ha]; ring
    _ ≤ (a.choose r * b.choose r) * (b-r) := Nat.mul_le_mul_left _ hle
    _ = a.choose r * (b.choose (r+1) * (r+1)) := by rw [hb]; ring
    _ = _ := by ring

open Finset

/-- Reflecting across the middle turns every summand in the upper
half into the negative of a nonnegative lower-half summand. -/
theorem paired_prefix_nonnegative (n d : ℕ) (f : ℕ → ℤ) (hd : d ≤ n)
    (hreflect : ∀ w ≤ n, f (n-w) = -f w)
    (hfirst : ∀ w, w ≤ n-w → 0 ≤ f w) : 0 ≤ ∑ w ∈ range (d+1), f w := by
  by_cases hmid : 2*d ≤ n
  · apply sum_nonneg
    intro i hi
    have := mem_range.mp hi
    apply hfirst
    omega
  have href : (∑ w ∈ range (n+1), f w) = ∑ w ∈ range (n+1), f (n-w) := by
    simpa using (sum_range_reflect f (n+1)).symm
  have hneg : (∑ w ∈ range (n+1), f w) = -(∑ w ∈ range (n+1), f w) := by
    calc
      _ = ∑ w ∈ range (n+1), -f w := by
        rw [href]
        apply sum_congr rfl
        intro w hw
        exact hreflect w (by have := mem_range.mp hw; omega)
      _ = -(∑ w ∈ range (n+1), f w) := sum_neg_distrib f
  have hsum : (∑ w ∈ range (n+1), f w) = 0 := by omega
  have hrest : ∑ w ∈ Ico (d+1) (n+1), f w ≤ 0 := by
    apply sum_nonpos
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    have hpos : 0 ≤ f (n-i) := hfirst _ (by omega)
    rw [hreflect i (by omega)] at hpos
    omega
  have hsplit := sum_range_add_sum_Ico f (show d+1 ≤ n+1 by omega)
  omega

private def runGain (n r w : ℕ) : ℤ :=
  if 0 < w ∧ w < n then
    ((w-1).choose r : ℤ) * ((n-w-1).choose (r+1) : ℤ) -
    ((w-1).choose (r+1) : ℤ) * ((n-w-1).choose r : ℤ)
  else 0

/-- The difference of the two fixed-boundary run counts stays
nonnegative when summed through any permissible radius. -/
theorem cumulative_matching_exterior (n d r : ℕ) (hd : d ≤ n) :
    0 ≤ ∑ w ∈ range (d+1), runGain n r w := by
  apply paired_prefix_nonnegative n d _ hd
  · intro w hw
    by_cases h : 0 < w ∧ w < n
    · have h' : 0 < n-w ∧ n-w < n := by omega
      unfold runGain
      rw [if_pos h', if_pos h, show n-(n-w)-1 = w-1 by omega]
      ring
    · have h' : ¬ (0 < n-w ∧ n-w < n) := by omega
      unfold runGain
      rw [if_neg h', if_neg h, neg_zero]
  · intro w hw
    unfold runGain
    split
    · exact sub_nonneg.mpr (by
        exact_mod_cast matching_exterior_counts (w-1) (n-w-1) r (by omega))
    · omega




end AlternatingArithmetic
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

private def weight {n : ℕ} (x : Fin n → Fin 2) : ℕ := hammingDist x (fun _ => 0)

private theorem opposite_distance {n : ℕ} (x : Fin n → Fin 2) :
    weight x + hammingDist x (fun _ => 1) = n := by
  have h (b : Fin 2) : b ≠ 1 ↔ ¬ b ≠ 0 := by fin_cases b <;> decide
  simpa [weight,hammingDist,h] using
    (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i ≠ 0))

private theorem constant_jumps {m : ℕ} (c : Fin 2) :
    jumps (fun _ : Fin (m+1) => c) = 0 := by simp [adjacent_sum]

private def endErrors {m : ℕ} (x : Fin (m+1) → Fin 2) : ℕ :=
  (if x 0 = 1 then 1 else 0) + (if x (Fin.last m) = 1 then 1 else 0)

private theorem loss_gain_conditions {m : ℕ} (x : Fin (m+1) → Fin 2) (s : ℕ) :
    ((2*(s+2) ≤ jumps x + endErrors x ∧ jumps x+2 < 2*(s+2)+endErrors x) ↔
      x 0 = 1 ∧ jumps x = 2*(s+1)) ∧
    ((jumps x + endErrors x < 2*(s+2) ∧ 2*(s+2)+endErrors x ≤ jumps x+2) ↔
      x 0 = 0 ∧ jumps x = 2*(s+1)) := by
  have stable (a b : Fin 2) (j : ℕ) (h : j%2 = if a=b then 0 else 1) :
      let e := (if a=1 then 1 else 0 : ℕ) + (if b=1 then 1 else 0)
      ((2*(s+2) ≤ j+e ∧ j+2 < 2*(s+2)+e) ↔ a=1 ∧ j=2*(s+1)) ∧
      ((j+e < 2*(s+2) ∧ 2*(s+2)+e ≤ j+2) ↔ a=0 ∧ j=2*(s+1)) := by
    fin_cases a <;> fin_cases b <;> simp_all
    all_goals omega
  exact stable _ _ _ (jumps_mod_two x)

private def shellCount (m : ℕ) (start : Fin 2) (w s : ℕ) : ℕ :=
  (univ.filter (fun x : Fin (m+1) → Fin 2 =>
    x 0 = start ∧ weight x = w ∧ jumps x = 2*(s+1))).card

private theorem shellCount_zero_or_full (m w s : ℕ) (start : Fin 2)
    (hw : w = 0 ∨ m+1 ≤ w) : shellCount m start w s = 0 := by
  classical
  unfold shellCount
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_, hweight, hjump⟩ := (mem_filter.mp hx).2
  rcases hw with hw | hw
  · have he : x = fun _ => 0 := hammingDist_eq_zero.mp (hweight.trans hw)
    rw [he,constant_jumps] at hjump
    omega
  · have he : x = fun _ => 1 := by
      apply hammingDist_eq_zero.mp
      have hf := opposite_distance x
      omega
    rw [he,constant_jumps] at hjump
    omega

private theorem shellCount_false (m w s : ℕ) (hw : 0 < w) (hb : w < m+1) :
    shellCount m 0 w s = (w-1).choose s * (m+1-w-1).choose (s+1) := by
  have h := card_project_run_class m (m+1-w) w (s+2) (s+1) 0
    (by omega) (by omega) hw (by omega) (by omega) (Or.inr rfl)
  unfold shellCount
  have hs : (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      x 0=0 ∧ weight x=w ∧ jumps x=2*(s+1))) =
      univ.filter (fun x : Fin (m+1) → Fin 2 =>
        x 0=0 ∧ hammingDist x (fun _ => 0)=w ∧ jumps x+1=s+2+(s+1)) := by
    apply filter_congr
    intro x _
    change x 0 = 0 ∧ hammingDist x (fun _ => 0) = w ∧ jumps x = 2*(s+1) ↔
      x 0 = 0 ∧ hammingDist x (fun _ => 0) = w ∧ jumps x+1 = s+2+(s+1)
    omega
  rw [hs,h,show s+2-1=s+1 by omega,show s+1-1=s by omega,mul_comm]

private theorem shellCount_true (m w s : ℕ) (hw : 0 < w) (hb : w < m+1) :
    shellCount m 1 w s = (w-1).choose (s+1) * (m+1-w-1).choose s := by
  have h := card_project_run_class m w (m+1-w) (s+2) (s+1) 1
    (by omega) hw (by omega) (by omega) (by omega) (Or.inr rfl)
  unfold shellCount
  have hs : (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      x 0=1 ∧ weight x=w ∧ jumps x=2*(s+1))) =
      univ.filter (fun x : Fin (m+1) → Fin 2 =>
        x 0=1 ∧ hammingDist x (fun _ => 1)=m+1-w ∧ jumps x+1=s+2+(s+1)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    have hdist := opposite_distance x
    omega
  rw [hs,h,show s+2-1=s+1 by omega,show s+1-1=s by omega]

private theorem prefix_shellCounts (m d s : ℕ) (hd : d ≤ m+1) :
    (∑ w ∈ range (d+1), shellCount m 1 w s) ≤
      ∑ w ∈ range (d+1), shellCount m 0 w s := by
  let f (w : ℕ) : ℤ := (shellCount m 0 w s : ℤ) - (shellCount m 1 w s : ℤ)
  have h := AlternatingArithmetic.paired_prefix_nonnegative (m+1) d f hd (by
    intro w hw
    by_cases hmid : 0 < w ∧ w < m+1
    · obtain ⟨h0, hn⟩ := hmid
      have h₁ : 0 < m+1-w := by omega
      have h₂ : m+1-w < m+1 := by omega
      simp only [f, shellCount_false _ w _ h0 hn, shellCount_true _ w _ h0 hn,
        shellCount_false _ (m+1-w) _ h₁ h₂, shellCount_true _ (m+1-w) _ h₁ h₂,
        show m+1-(m+1-w)-1=w-1 by omega, Nat.cast_mul]
      ring
    · have hz : w=0 ∨ m+1≤w := by omega
      have hx : m+1-w=0 ∨ m+1 ≤ m+1-w := by omega
      simp [f, shellCount_zero_or_full _ _ _ _ hz, shellCount_zero_or_full _ _ _ _ hx]) (by
    intro w hw
    by_cases hmid : 0 < w ∧ w < m+1
    · obtain ⟨h0, hn⟩ := hmid
      simp only [f,shellCount_false _ _ _ h0 hn,shellCount_true _ _ _ h0 hn]
      exact sub_nonneg.mpr (by exact_mod_cast
        AlternatingArithmetic.matching_exterior_counts (w-1) (m+1-w-1) s (by omega))
    · have hz : w=0 ∨ m+1≤w := by omega
      simp [f,shellCount_zero_or_full _ _ _ _ hz])
  simp only [f, sum_sub_distrib, ← Nat.cast_sum, sub_nonneg] at h
  exact_mod_cast h

private theorem prefix_sum_card (m d s : ℕ) (b : Fin 2) :
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x ≤ d ∧ x 0=b ∧ jumps x=2*(s+1))).card =
      ∑ w ∈ range (d+1), shellCount m b w s := by
  classical
  let U := univ.filter (fun x : Fin (m+1) → Fin 2 =>
    weight x ≤ d ∧ x 0=b ∧ jumps x=2*(s+1))
  have he := card_eq_sum_card_fiberwise (f := @weight (m+1)) (s := U) (t := range (d+1))
    (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2.1))
  change U.card = _
  rw [he]
  apply sum_congr rfl
  intro w hw
  have hd : w ≤ d := Nat.le_of_lt_succ (mem_range.mp hw)
  unfold shellCount
  congr 1
  ext x
  simp only [U,mem_filter,mem_univ,true_and]
  omega

/-- Fix matching exterior bits of an alternating interval. In error
coordinates the two boundary conditions have the following cumulative
comparison for every distance cutoff and every even jump threshold at
least four. -/
theorem padded_threshold_comparison (m d s : ℕ) :
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x ≤ d ∧ 2*(s+2) ≤ jumps x + endErrors x)).card ≤
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x ≤ d ∧ 2*(s+2)+endErrors x ≤ jumps x+2)).card := by
  classical
  let D := min d (m+1)
  have hD : D ≤ m+1 := Nat.min_le_right _ _
  have cap (x : Fin (m+1) → Fin 2) : weight x ≤ d ↔ weight x ≤ D := by
    have h : weight x ≤ m+1 := by
      simpa [weight] using (hammingDist_le_card_fintype (x := x) (y := fun _ => 0))
    simp only [D, le_min_iff]
    omega
  simp only [cap]
  let B := univ.filter (fun x : Fin (m+1) → Fin 2 => weight x ≤ D)
  let P (x : Fin (m+1) → Fin 2) := 2*(s+2) ≤ jumps x + endErrors x
  let Q (x : Fin (m+1) → Fin 2) := 2*(s+2)+endErrors x ≤ jumps x+2
  change (univ.filter (fun x => weight x ≤ D ∧ P x)).card ≤
    (univ.filter (fun x => weight x ≤ D ∧ Q x)).card
  simp only [← filter_filter]
  apply exchange B P Q
  have hl : B.filter (fun x => P x ∧ ¬Q x) =
      univ.filter (fun x : Fin (m+1) → Fin 2 => weight x ≤ D ∧ x 0=1 ∧ jumps x=2*(s+1)) := by
    ext x
    simp only [B,P,Q,mem_filter,mem_univ,true_and,not_le,loss_gain_conditions]
  have hg : B.filter (fun x => ¬P x ∧ Q x) =
      univ.filter (fun x : Fin (m+1) → Fin 2 => weight x ≤ D ∧ x 0=0 ∧ jumps x=2*(s+1)) := by
    ext x
    simp only [B,P,Q,mem_filter,mem_univ,true_and,not_le]
    exact and_congr_right (fun _ => (loss_gain_conditions x s).2)
  rw [hl,hg,prefix_sum_card,prefix_sum_card]
  exact prefix_shellCounts m D s hD

private theorem no_jumps_constant {m : ℕ} (x : Fin (m+1) → Fin 2) (h : jumps x = 0) :
    x = fun _ => x 0 := by
  have hj (i : Fin m) : x i.castSucc = x i.succ := by
    rw [adjacent_sum] at h
    by_contra hn
    have hf := single_le_sum (f := fun i : Fin m =>
      if x i.castSucc ≠ x i.succ then (1 : ℕ) else 0)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    rw [if_pos hn,h] at hf
    omega
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (hj i).symm.trans ih

private theorem padded_threshold_two (m d : ℕ) :
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x ≤ d ∧ 2 ≤ jumps x + endErrors x)).card ≤
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x ≤ d ∧ 2+endErrors x ≤ jumps x+2)).card := by
  classical
  let B := univ.filter (fun x : Fin (m+1) → Fin 2 => weight x ≤ d)
  let P (x : Fin (m+1) → Fin 2) := 2 ≤ jumps x + endErrors x
  let Q (x : Fin (m+1) → Fin 2) := 2+endErrors x ≤ jumps x+2
  change (univ.filter (fun x => weight x ≤ d ∧ P x)).card ≤
    (univ.filter (fun x => weight x ≤ d ∧ Q x)).card
  simp only [← filter_filter]
  apply exchange B P Q
  apply card_le_card_of_injOn (f := fun _ _ => 0)
  · intro x hx
    have h0 : (fun _ : Fin (m+1) => (0 : Fin 2)) ∈ B := by exact mem_filter.mpr ⟨mem_univ _, by simp [weight]⟩
    exact mem_filter.mpr ⟨h0, by simp [P,Q,endErrors,constant_jumps]⟩
  · have loss (x : Fin (m+1) → Fin 2) (hx : x ∈ B.filter (fun x => P x ∧ ¬ Q x)) :
        x = fun _ => 1 := by
      have hc (a b : Fin 2) (j : ℕ) (h : j%2 = if a=b then 0 else 1) :
          let e := (if a=1 then 1 else 0 : ℕ) + (if b=1 then 1 else 0)
          2 ≤ j+e → j+2 < 2+e → a=1 ∧ j=0 := by
        fin_cases a <;> fin_cases b <;> simp_all
        all_goals omega
      obtain ⟨_,hp,hq⟩ := mem_filter.mp hx
      obtain ⟨hstart,hj⟩ := hc _ _ _ (jumps_mod_two x) hp (Nat.lt_of_not_ge hq)
      simpa [hstart] using no_jumps_constant x hj
    intro x hx y hy _
    rw [loss x hx,loss y hy]

theorem padded_comparison (m d k : ℕ) :
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x ≤ d ∧ k ≤ jumps x + endErrors x)).card ≤
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x ≤ d ∧ k+endErrors x ≤ jumps x+2)).card := by
  classical
  let r := (k+1)/2
  have hc (a b : Fin 2) (j : ℕ) (h : j%2 = if a=b then 0 else 1) :
      let e := (if a=1 then 1 else 0 : ℕ) + (if b=1 then 1 else 0)
      (k ≤ j+e ↔ 2*r ≤ j+e) ∧ (k+e ≤ j+2 ↔ 2*r+e ≤ j+2) := by
    dsimp [r]
    fin_cases a <;> fin_cases b <;> simp_all
    all_goals omega
  have hp (x : Fin (m+1) → Fin 2) : k ≤ jumps x + endErrors x ↔
      2*r ≤ jumps x + endErrors x := (hc _ _ _ (jumps_mod_two x)).1
  have hq (x : Fin (m+1) → Fin 2) : k+endErrors x ≤ jumps x+2 ↔
      2*r+endErrors x ≤ jumps x+2 := (hc _ _ _ (jumps_mod_two x)).2
  simp only [hp,hq]
  rcases r with _ | r
  · have e0 (x : Fin (m+1) → Fin 2) : endErrors x ≤ jumps x+2 := by
      unfold endErrors
      split <;> split <;> omega
    simp [e0]
  rcases r with _ | r
  · exact padded_threshold_two m d
  · exact padded_threshold_comparison m d r

/-- In the left half of the weight distribution the favorable boundary
condition wins pointwise in each exact weight layer. -/
theorem padded_layer_comparison (m w k : ℕ) (hw : 2*w ≤ m+1) :
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x=w ∧ k ≤ jumps x+endErrors x)).card ≤ 
    (univ.filter (fun x : Fin (m+1) → Fin 2 =>
      weight x=w ∧ k+endErrors x ≤ jumps x+2)).card := by
  classical
  let r := (k+1)/2
  have hc (a b : Fin 2) (j : ℕ) (h : j%2 = if a=b then 0 else 1) :
      let e := (if a=1 then 1 else 0 : ℕ) + (if b=1 then 1 else 0)
      (k ≤ j+e ↔ 2*r ≤ j+e) ∧ (k+e ≤ j+2 ↔ 2*r+e ≤ j+2) := by
    dsimp [r]
    fin_cases a <;> fin_cases b <;> simp_all
    all_goals omega
  have hp (x : Fin (m+1) → Fin 2) : k ≤ jumps x+endErrors x ↔
      2*r ≤ jumps x+endErrors x := (hc _ _ _ (jumps_mod_two x)).1
  have hq (x : Fin (m+1) → Fin 2) : k+endErrors x ≤ jumps x+2 ↔
      2*r+endErrors x ≤ jumps x+2 := (hc _ _ _ (jumps_mod_two x)).2
  simp only [hp,hq]
  rcases r with _ | r
  · have h (x : Fin (m+1) → Fin 2) : endErrors x ≤ jumps x+2 := by
      unfold endErrors
      split <;> split <;> omega
    simp [h]
  rcases r with _ | s
  · apply card_mono
    intro x hx
    obtain ⟨_,hwt,hP⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _,hwt,?_⟩
    by_contra hQ
    have he (a b : Fin 2) (j : ℕ) (h : j%2 = if a=b then 0 else 1) :
        let e := (if a=1 then 1 else 0 : ℕ) + (if b=1 then 1 else 0)
        2 ≤ j+e → ¬2+e ≤ j+2 → a=1 ∧ j=0 := by
      fin_cases a <;> fin_cases b <;> simp_all
      all_goals omega
    obtain ⟨h1,hz⟩ := he _ _ _ (jumps_mod_two x) hP hQ
    have hconst := no_jumps_constant x hz
    have hd := opposite_distance x
    have hzero : hammingDist x (fun _ => 1)=0 := hammingDist_eq_zero.mpr (by simpa [h1] using hconst)
    omega
  · let B := univ.filter (fun x : Fin (m+1) → Fin 2 => weight x=w)
    let P (x : Fin (m+1) → Fin 2) := 2*(s+2) ≤ jumps x+endErrors x
    let Q (x : Fin (m+1) → Fin 2) := 2*(s+2)+endErrors x ≤ jumps x+2
    change (univ.filter (fun x => weight x=w ∧ P x)).card ≤ 
      (univ.filter (fun x => weight x=w ∧ Q x)).card
    simp only [← filter_filter]
    apply exchange B P Q
    have hl : (B.filter (fun x => P x ∧ ¬Q x)).card = shellCount m 1 w s := by
      unfold shellCount
      congr 1
      ext x
      simp only [B,P,Q,mem_filter,mem_univ,true_and,not_le,loss_gain_conditions]
      tauto
    have hg : (B.filter (fun x => ¬P x ∧ Q x)).card = shellCount m 0 w s := by
      unfold shellCount
      congr 1
      ext x
      simp only [B,P,Q,mem_filter,mem_univ,true_and,not_le]
      rw [(loss_gain_conditions x s).2]
      tauto
    rw [hl,hg]
    by_cases hz : w=0
    · rw [shellCount_zero_or_full _ _ _ _ (Or.inl hz),shellCount_zero_or_full _ _ _ _ (Or.inl hz)]
    · have h0 : 0 < w := by omega
      have hn : w < m+1 := by omega
      rw [shellCount_true _ _ _ h0 hn,shellCount_false _ _ _ h0 hn]
      exact AlternatingArithmetic.matching_exterior_counts _ _ _ (by omega)

private def paddedOld (m k d : ℕ) : ℕ :=
  (univ.filter (fun x : Fin (m+1) → Fin 2 =>
    weight x ≤ d ∧ k ≤ jumps x+endErrors x)).card

private def paddedNew (m k d : ℕ) : ℕ :=
  (univ.filter (fun x : Fin (m+1) → Fin 2 =>
    weight x ≤ d ∧ k+endErrors x ≤ jumps x+2)).card

private def weightBand {m : ℕ} (T : (Fin (m+1) → Fin 2) → Prop)
    [DecidablePred T] (lo hi : ℕ) : Finset (Fin (m+1) → Fin 2) :=
  univ.filter (fun x => (lo < weight x ∧ weight x ≤ hi) ∧ T x)

private theorem splitBand {m : ℕ} (T : (Fin (m+1) → Fin 2) → Prop)
    [DecidablePred T] (lo hi : ℕ) (hlo : lo ≤ hi) :
    (univ.filter (fun x => weight x ≤ hi ∧ T x)).card =
      (univ.filter (fun x => weight x ≤ lo ∧ T x)).card + (weightBand T lo hi).card := by
  have h := card_filter_add_card_filter_not
    (s := univ.filter (fun x => weight x ≤ hi ∧ T x)) (fun x => weight x ≤ lo)
  have he₁ : (univ.filter (fun x => weight x ≤ hi ∧ T x)).filter (fun x => weight x ≤ lo) =
      univ.filter (fun x => weight x ≤ lo ∧ T x) := by
    rw [filter_filter]
    apply filter_congr
    intro x _
    exact ⟨fun hx => ⟨hx.2,hx.1.2⟩, fun hx => ⟨⟨hx.1.trans hlo,hx.2⟩,hx.1⟩⟩
  have he₂ : (univ.filter (fun x => weight x ≤ hi ∧ T x)).filter (fun x => ¬weight x ≤ lo) =
      weightBand T lo hi := by
    ext x
    simp [weightBand,not_le,and_comm,and_assoc]
  rw [he₁,he₂] at h
  exact h.symm

private theorem countBand {m : ℕ} (T : (Fin (m+1) → Fin 2) → Prop)
    [DecidablePred T] (lo hi : ℕ) :
    (weightBand T lo hi).card = ∑ w ∈ Ioc lo hi, (univ.filter (fun x => weight x=w ∧ T x)).card := by
  rw [card_eq_sum_card_fiberwise (f:=weight) (t:=Ioc lo hi)
    (fun x hx => mem_Ioc.mpr (mem_filter.mp hx).2.1)]
  apply sum_congr rfl
  intro w hw
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hw
  congr 1
  unfold weightBand
  rw [filter_filter]
  apply filter_congr
  intro x _
  exact ⟨fun hx => ⟨hx.2,hx.1.2⟩, fun hx => ⟨⟨⟨hx.1.symm ▸ hlo,hx.1.symm ▸ hhi⟩,hx.2⟩,hx.1⟩⟩

/-- The advantage of the favorable boundary condition is nondecreasing
when adding layers that are at most half the interior length. -/
theorem padded_gap_nondecreasing (m k lo hi : ℕ) (hlo : lo ≤ hi) (hhi : 2*hi ≤ m+1) :
    paddedOld m k hi + paddedNew m k lo ≤ paddedNew m k hi + paddedOld m k lo := by
  have hband : (weightBand (fun x : Fin (m+1) → Fin 2 => k ≤ jumps x+endErrors x) lo hi).card ≤
      (weightBand (fun x : Fin (m+1) → Fin 2 => k+endErrors x ≤ jumps x+2) lo hi).card := by
    rw [countBand,countBand]
    apply sum_le_sum
    intro w hw
    have := (mem_Ioc.mp hw).2
    exact padded_layer_comparison m w k (by omega)
  unfold paddedOld paddedNew
  rw [splitBand _ lo hi hlo, splitBand _ lo hi hlo]
  omega




end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

private def paddedJumps {m : ℕ} (a b : Fin 2) (x : Fin (m+1) → Fin 2) : ℕ :=
  jumps x + (if x 0 ≠ a then 1 else 0) + (if x (Fin.last m) ≠ b then 1 else 0)

private def fixedVolume {m : ℕ} (a b : Fin 2) (k d : ℕ) (y : Fin (m+1) → Fin 2) : ℕ :=
  (univ.filter fun x => hammingDist x y ≤ d ∧ paddedJumps a b x ≤ k).card

private def shift {m : ℕ} (y e : Fin (m+1) → Fin 2) : Fin (m+1) → Fin 2 :=
  fun i => e i + y i

private theorem shift_twice {m : ℕ} (y e : Fin (m+1) → Fin 2) : shift y (shift y e) = e := by
  funext i
  change e i + y i + y i = e i
  generalize e i = a
  generalize y i = b
  fin_cases a <;> fin_cases b <;> decide

private theorem dist_shift {m : ℕ} (y e : Fin (m+1) → Fin 2) :
    hammingDist (shift y e) y = weight e := by
  have hh := hammingDist_comp (x := e) (y := fun _ => 0) (fun i b => b+y i)
    (fun _ _ _ h => add_right_cancel h)
  change hammingDist (fun i => e i + y i) y = hammingDist e (fun _ => 0)
  have he : (fun i => (0 : Fin 2) + y i) = y := funext fun i => zero_add (y i)
  rw [he] at hh
  exact hh

private theorem shifts_alt_sum {m : ℕ} (y e : Fin (m+1) → Fin 2)
    (halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ) :
    jumps (shift y e) + jumps e = m := by
  rw [adjacent_sum,adjacent_sum,← sum_add_distrib]
  have h (i : Fin m) : (if shift y e i.castSucc ≠ shift y e i.succ then 1 else 0) +
      (if e i.castSucc ≠ e i.succ then 1 else 0 : ℕ) = 1 := by
    have he := halt i
    unfold shift
    generalize e i.castSucc = a
    generalize e i.succ = b
    generalize y i.castSucc = c at he ⊢
    generalize y i.succ = f at he ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases f <;> simp_all
  calc
    _ = ∑ _i : Fin m, (1 : ℕ) := sum_congr rfl (fun i _ => h i)
    _ = m := by simp

private theorem opposite_end (e y : Fin 2) :
    (if e+y ≠ y+1 then 1 else 0 : ℕ) + (if e=1 then 1 else 0) = 1 := by
  fin_cases e <;> fin_cases y <;> decide

private theorem matching_end (e y : Fin 2) :
    (if e+y ≠ y then 1 else 0 : ℕ) = (if e=1 then 1 else 0) := by
  fin_cases e <;> fin_cases y <;> decide

theorem count_opposite_pads {m : ℕ} (k d : ℕ) (y : Fin (m+1) → Fin 2)
    (halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ) :
    fixedVolume (y 0+1) (y (Fin.last m)+1) k d y =
    (univ.filter (fun e : Fin (m+1) → Fin 2 =>
      weight e ≤ d ∧ m+2-k ≤ jumps e + endErrors e)).card := by
  classical
  let E : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
    ⟨shift y,shift y,shift_twice y,shift_twice y⟩
  symm
  unfold fixedVolume
  apply card_equiv E
  intro e
  change _ ↔ shift y e ∈ _
  simp only [mem_filter,mem_univ,true_and,dist_shift]
  have hs := shifts_alt_sum y e halt
  have h0 := opposite_end (e 0) (y 0)
  have h1 := opposite_end (e (Fin.last m)) (y (Fin.last m))
  unfold paddedJumps endErrors shift at *
  omega

theorem count_matching_pads {m : ℕ} (k d : ℕ) (y : Fin (m+1) → Fin 2)
    (halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ) :
    fixedVolume (y 0) (y (Fin.last m)) k d y =
    (univ.filter (fun e : Fin (m+1) → Fin 2 =>
      weight e ≤ d ∧ m+2-k + endErrors e ≤ jumps e + 2)).card := by
  classical
  let E : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
    ⟨shift y,shift y,shift_twice y,shift_twice y⟩
  symm
  unfold fixedVolume
  apply card_equiv E
  intro e
  change _ ↔ shift y e ∈ _
  simp only [mem_filter,mem_univ,true_and,dist_shift]
  have hs := shifts_alt_sum y e halt
  have h0 := matching_end (e 0) (y 0)
  have h1 := matching_end (e (Fin.last m)) (y (Fin.last m))
  have he : endErrors e ≤ 2 := by unfold endErrors; split <;> split <;> omega
  unfold paddedJumps endErrors shift at *
  omega

/-- For an alternating interior, fixed exterior bits opposite to the
current endpoints favor complementing the whole interior. The local
cutoff and the local radius are arbitrary. -/
theorem alternating_fixed_pads_volume {m : ℕ} (k d : ℕ) (y : Fin (m+1) → Fin 2)
    (halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ) :
    fixedVolume (y 0+1) (y (Fin.last m)+1) k d y ≤
    fixedVolume (y 0+1) (y (Fin.last m)+1) k d (fun i => y i+1) := by
  have halt' (i : Fin m) : y i.castSucc+1 ≠ y i.succ+1 :=
    fun he => halt i (add_right_cancel he)
  rw [count_opposite_pads k d y halt]
  rw [count_matching_pads k d (fun i => y i+1) halt']
  exact padded_comparison m d (m+2-k)

private theorem count_relative_pads {m : ℕ} (k d : ℕ) (y : Fin (m+1) → Fin 2)
    (a b : Fin 2) (halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ) :
    fixedVolume (a + y 0) (b + y (Fin.last m)) k d y =
    (univ.filter (fun e : Fin (m+1) → Fin 2 =>
      weight e ≤ d ∧ m + (if e 0 ≠ a then 1 else 0) +
        (if e (Fin.last m) ≠ b then 1 else 0) ≤ k + jumps e)).card := by
  classical
  let E : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
    ⟨shift y,shift y,shift_twice y,shift_twice y⟩
  symm
  unfold fixedVolume
  apply card_equiv E
  intro e
  change _ ↔ shift y e ∈ _
  simp only [mem_filter,mem_univ,true_and,dist_shift]
  have hs := shifts_alt_sum y e halt
  unfold paddedJumps shift at hs ⊢
  simp only [ne_eq, add_left_inj]
  omega

private def reverse {m : ℕ} (e : Fin (m+1) → Fin 2) : Fin (m+1) → Fin 2 :=
  fun i => e i.rev

private theorem reverse_twice {m : ℕ} (e : Fin (m+1) → Fin 2) :
    reverse (reverse e) = e := by funext i; simp [reverse]

private theorem weight_reverse {m : ℕ} (e : Fin (m+1) → Fin 2) :
    weight (reverse e) = weight e := by
  unfold weight hammingDist
  apply card_equiv Fin.revPerm
  intro i
  unfold reverse
  simp only [mem_filter,mem_univ,true_and,Fin.revPerm_apply]

private theorem jumps_reverse {m : ℕ} (e : Fin (m+1) → Fin 2) :
    jumps (reverse e) = jumps e := by
  rw [adjacent_sum,adjacent_sum]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp only [reverse,Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply]
  exact if_congr ne_comm rfl rfl

/-- With exactly one exterior bit equal to its neighboring center bit,
complementing an alternating interior preserves the conditional volume. -/
theorem alternating_one_matching_pad {m : ℕ} (k d : ℕ) (y : Fin (m+1) → Fin 2)
    (a b : Fin 2) (hab : a ≠ b)
    (halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ) :
    fixedVolume (a + y 0) (b + y (Fin.last m)) k d y =
    fixedVolume (a + y 0) (b + y (Fin.last m)) k d (fun i => y i+1) := by
  have halt' (i : Fin m) : y i.castSucc+1 ≠ y i.succ+1 :=
    fun he => halt i (add_right_cancel he)
  have hswap (v w z : Fin 2) (hne : v ≠ w) : w + (z+1) = v+z := by
    fin_cases v <;> fin_cases w <;> fin_cases z <;> simp_all
  rw [count_relative_pads k d y a b halt]
  rw [← hswap a b (y 0) hab, ← hswap b a (y (Fin.last m)) hab.symm]
  rw [count_relative_pads k d (fun i => y i+1) b a halt']
  let E : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
    ⟨reverse,reverse,reverse_twice,reverse_twice⟩
  apply card_equiv E
  intro e
  change _ ↔ reverse e ∈ _
  simp only [mem_filter,mem_univ,true_and,weight_reverse,jumps_reverse]
  have h0 : reverse e 0 = e (Fin.last m) := by simp [reverse]
  have h1 : reverse e (Fin.last m) = e 0 := by simp [reverse]
  rw [h0,h1]
  omega

/-- A fixed exterior that matches at least one of the two old center
bits just outside the interior never obstructs the block complement.
The old exterior center bits are taken opposite to the inner ones. -/
theorem alternating_matching_pad_comparison {m : ℕ} (k d : ℕ)
    (y : Fin (m+1) → Fin 2) (a b : Fin 2)
    (hex : a = y 0+1 ∨ b = y (Fin.last m)+1)
    (halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ) :
    fixedVolume a b k d y ≤ fixedVolume a b k d (fun i => y i+1) := by
  have end_choice (u v : Fin 2) (h : u ≠ v+1) : u = v := by
    fin_cases u <;> fin_cases v <;> first | decide | exact (h rfl).elim
  by_cases ha : a = y 0+1
  · by_cases hb : b = y (Fin.last m)+1
    · rw [ha,hb]
      exact alternating_fixed_pads_volume k d y halt
    · rw [ha,end_choice b _ hb]
      have h := alternating_one_matching_pad k d y 1 0 (by decide) halt
      simpa only [zero_add, add_comm (1 : Fin 2)] using h.le
  · have hb := hex.resolve_left ha
    rw [end_choice a _ ha,hb]
    have h := alternating_one_matching_pad k d y 0 1 (by decide) halt
    simpa only [zero_add, add_comm (1 : Fin 2)] using h.le




end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

private abbrev Word (n : ℕ) := Fin n → Fin 2

theorem hamming_append {p q : ℕ} (a c : Word p) (b d : Word q) :
    hammingDist (Fin.append a b) (Fin.append c d) = hammingDist a c + hammingDist b d := by
  simp only [hammingDist,card_filter,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem jumps_append {p q : ℕ} (a : Word (p+1)) (b : Word (q+1)) :
    jumps (Fin.append a b) = jumps a + jumps b + (if a (Fin.last p) ≠ b 0 then 1 else 0) := by
  let w : Word (p+1+q+1) := Fin.append (m:=p+1) (n:=q+1) a b
  change jumps w = _
  rw [adjacent_sum (m:=p+1+q) w,adjacent_sum a,adjacent_sum b,
    Fin.sum_univ_add (a:=p+1) (b:=q),Fin.sum_univ_castSucc (n:=p)]
  have ht (i : Fin p) : (i.castSucc.castAdd q).castSucc = i.castSucc.castAdd (q+1) :=
    Fin.ext rfl
  have hu (i : Fin p) : (i.castSucc.castAdd q).succ = i.succ.castAdd (q+1) :=
    Fin.ext rfl
  have hv : ((Fin.last p).castAdd q).castSucc = (Fin.last p).castAdd (q+1) :=
    Fin.ext rfl
  have hw : ((Fin.last p).castAdd q).succ = (0 : Fin (q+1)).natAdd (p+1) :=
    Fin.ext rfl
  have hx (i : Fin q) : (i.natAdd (p+1)).castSucc = i.castSucc.natAdd (p+1) :=
    Fin.ext rfl
  have hy (i : Fin q) : (i.natAdd (p+1)).succ = i.succ.natAdd (p+1) :=
    Fin.ext (by simp; omega)
  simp only [ht,hu,hv,hw,hx,hy,w,Fin.append_left,Fin.append_right]
  omega

private def joinThree {p q r : ℕ} (a : Word p) (b : Word q) (c : Word r) : Word (p+q+r) :=
  Fin.append (Fin.append a b) c

private def joinEquiv (p q r : ℕ) : Word p × Word q × Word r ≃ Word (p+q+r) where
  toFun x := joinThree x.1 x.2.1 x.2.2
  invFun x :=
    (fun i => x ((i.castAdd q).castAdd r),
     fun i => x ((i.natAdd p).castAdd r),
     fun i => x (i.natAdd (p+q)))
  left_inv := by
    rintro ⟨a,b,c⟩
    simp [joinThree]
  right_inv := by
    intro x
    change Fin.append (Fin.append (fun i : Fin p => x ((i.castAdd q).castAdd r))
      (fun i : Fin q => x ((i.natAdd p).castAdd r))) (fun i : Fin r => x (i.natAdd (p+q))) = x
    rw [Fin.append_castAdd_natAdd (f := fun i : Fin (p+q) => x (i.castAdd r)),
      Fin.append_castAdd_natAdd (f := x)]

theorem hamming_joinThree {p q r : ℕ} (a a' : Word p) (b b' : Word q) (c c' : Word r) :
    hammingDist (joinThree a b c) (joinThree a' b' c') =
      hammingDist a a' + hammingDist c c' + hammingDist b b' := by
  simp only [joinThree,hamming_append]
  omega

theorem jumps_joinThree {p q r : ℕ}
    (a : Word (p+1)) (b : Word (q+1)) (c : Word (r+1)) :
    jumps (joinThree a b c) = jumps a + jumps c + paddedJumps (a (Fin.last p)) (c 0) b := by
  have hlast : Fin.last (p+1+q) = (Fin.last q).natAdd (p+1) := Fin.ext rfl
  unfold joinThree
  rw [jumps_append (p := p+1+q), jumps_append a b, hlast, Fin.append_right]
  unfold paddedJumps
  have hswap : (if a (Fin.last p) ≠ b 0 then 1 else 0 : ℕ) =
      (if b 0 ≠ a (Fin.last p) then 1 else 0) := if_congr ne_comm rfl rfl
  omega

theorem jumps_complement {p : ℕ} (a : Word (p+1)) : jumps (fun i => a i+1) = jumps a := by
  rw [adjacent_sum,adjacent_sum]
  apply sum_congr rfl
  intro i _
  exact if_congr ((add_right_cancel_iff (a := (1 : Fin 2))).not) rfl rfl


end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

private def outsideVolume {p q r : ℕ} (k d : ℕ)
    (a yL : Word (p+1)) (c yR : Word (r+1)) (yM : Word (q+1)) : ℕ :=
  if jumps a+jumps c ≤ k ∧ hammingDist a yL+hammingDist c yR ≤ d then
    fixedVolume (a (Fin.last p)) (c 0) (k-(jumps a+jumps c))
      (d-(hammingDist a yL+hammingDist c yR)) yM
  else 0

theorem volume_partition {p q r : ℕ} (k d : ℕ)
    (yL : Word (p+1)) (yM : Word (q+1)) (yR : Word (r+1)) :
    volume (p+1+(q+1)+(r+1)) k d (joinThree yL yM yR) =
      ∑ a : Word (p+1), ∑ c : Word (r+1), outsideVolume k d a yL c yR yM := by
  classical
  let e : Word (p+1) × Word (r+1) × Word (q+1) ≃ Word (p+1+(q+1)+(r+1)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (joinEquiv _ _ _)
  unfold volume
  rw [card_filter]
  let f (x : Word (p+1+(q+1)+(r+1))) :=
    if jumps x ≤ k ∧ hammingDist x (joinThree yL yM yR) ≤ d then (1 : ℕ) else 0
  change (∑ x, f x) = _
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  change (∑ b : Word (q+1), f (joinThree a b c)) = _
  simp only [f,jumps_joinThree,hamming_joinThree,outsideVolume]
  by_cases h : jumps a+jumps c ≤ k ∧ hammingDist a yL+hammingDist c yR ≤ d
  · rw [if_pos h]
    unfold fixedVolume
    rw [card_filter]
    apply sum_congr rfl
    intro b _
    exact if_congr (by omega) rfl rfl
  · rw [if_neg h]
    apply sum_eq_zero
    intro b _
    apply if_neg
    omega

/-- Glue the fixed-exterior theorem into the full volume. Exterior
assignments with neither neighbor matching can be discarded if they
have no admissible old word. -/
theorem flip_alternating_middle {p q r : ℕ} (k d : ℕ)
    (yL : Word (p+1)) (yM : Word (q+1)) (yR : Word (r+1))
    (hl : yL (Fin.last p) = yM 0 + 1)
    (hr : yR 0 = yM (Fin.last q) + 1)
    (halt : ∀ i : Fin q, yM i.castSucc ≠ yM i.succ)
    (blocked : ∀ a b c, a (Fin.last p) ≠ yL (Fin.last p) → c 0 ≠ yR 0 →
      jumps (joinThree a b c) ≤ k →
      hammingDist (joinThree a b c) (joinThree yL yM yR) ≤ d → False) :
    volume (p+1+(q+1)+(r+1)) k d (joinThree yL yM yR) ≤
      volume (p+1+(q+1)+(r+1)) k d (joinThree yL (fun i => yM i+1) yR) := by
  rw [volume_partition,volume_partition]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro c _
  by_cases h : jumps a+jumps c ≤ k ∧ hammingDist a yL+hammingDist c yR ≤ d
  · simp only [outsideVolume,if_pos h]
    by_cases hm : a (Fin.last p) = yL (Fin.last p) ∨ c 0 = yR 0
    · apply alternating_matching_pad_comparison _ _ yM
      · simpa [hl,hr] using hm
      · exact halt
    · push Not at hm
      have hzero : fixedVolume (a (Fin.last p)) (c 0) (k-(jumps a+jumps c))
          (d-(hammingDist a yL+hammingDist c yR)) yM = 0 := by
        unfold fixedVolume
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hd,hj⟩ := (mem_filter.mp hb).2
        apply blocked a b c hm.1 hm.2
        · rw [jumps_joinThree]; omega
        · rw [hamming_joinThree]; omega
      rw [hzero]
      exact Nat.zero_le _
  · simp [outsideVolume,h]


end RunCounts
end

section
open OMA.S_mo_491521 OMA.R_mo_491521_R2 HammingLocal

namespace RunCounts

private abbrev Edges (p q r : ℕ) := (p+1)+(q+1)+r

/-- The end of a word supplies one unit of defect, and a padded
endpoint that touches an exterior flat edge supplies two. -/
private def guardCost (p : ℕ) : ℕ := if p = 0 then 1 else 2

private def nearLeft (p : ℕ) : Fin (p+1) :=
  ⟨p-1, by omega⟩

private def nearRight (r : ℕ) : Fin (r+1) :=
  ⟨min 1 r, by omega⟩

private def leftFlat (p q r : ℕ) : Fin (Edges p q r) :=
  ⟨p-1, by unfold Edges; omega⟩

private def rightFlat (p q r : ℕ) (hr : 0 < r) : Fin (Edges p q r) :=
  ⟨p+1+(q+1), by unfold Edges; omega⟩

private theorem first_join {p q r : ℕ} (a : Word (p+1)) (b : Word (q+1)) (c : Word (r+1)) :
    joinThree a b c 0 = a 0 := by
  have h : (0 : Fin (Edges p q r+1)) = (((0 : Fin (p+1)).castAdd (q+1)).castAdd (r+1)) :=
    Fin.ext rfl
  rw [h]
  simp [joinThree]

private theorem last_join {p q r : ℕ} (a : Word (p+1)) (b : Word (q+1)) (c : Word (r+1)) :
    joinThree a b c (Fin.last (Edges p q r)) = c (Fin.last r) := by
  have h : Fin.last (Edges p q r) = (Fin.last r).natAdd (p+1+(q+1)) := Fin.ext (by
    simp only [Fin.val_last,Fin.val_natAdd,Edges])
  rw [h]
  exact Fin.append_right _ _ _

private theorem left_edge_values {p q r : ℕ} (a : Word (p+1)) (b : Word (q+1))
    (c : Word (r+1)) (hp : 0 < p) :
    joinThree a b c (leftFlat p q r).castSucc = a (nearLeft p) ∧
      joinThree a b c (leftFlat p q r).succ = a (Fin.last p) := by
  have h₀ : (leftFlat p q r).castSucc = ((nearLeft p).castAdd (q+1)).castAdd (r+1) :=
    Fin.ext rfl
  have h₁ : (leftFlat p q r).succ = ((Fin.last p).castAdd (q+1)).castAdd (r+1) :=
    Fin.ext (by change p-1+1=p; omega)
  simp only [h₀,h₁,joinThree,Fin.append_left,and_self]

private theorem right_edge_values {p q r : ℕ} (a : Word (p+1)) (b : Word (q+1))
    (c : Word (r+1)) (hr : 0 < r) :
    joinThree a b c (rightFlat p q r hr).castSucc = c 0 ∧
      joinThree a b c (rightFlat p q r hr).succ = c (nearRight r) := by
  have h₀ : (rightFlat p q r hr).castSucc = (0 : Fin (r+1)).natAdd (p+1+(q+1)) :=
    Fin.ext (by simp [rightFlat])
  have h₁ : (rightFlat p q r hr).succ = (nearRight r).natAdd (p+1+(q+1)) :=
    Fin.ext (by simp only [Fin.val_succ,Fin.val_natAdd,rightFlat,nearRight]; omega)
  simp only [h₀,h₁,joinThree,Fin.append_right,and_self]

private theorem guard_penalty {p q r : ℕ}
    (yL a : Word (p+1)) (yM b : Word (q+1)) (yR c : Word (r+1))
    (hfl : yL (nearLeft p) = yL (Fin.last p))
    (hfr : yR 0 = yR (nearRight r))
    (ha : a (Fin.last p) ≠ yL (Fin.last p)) (hc : c 0 ≠ yR 0) :
    jumps (joinThree yL yM yR) + guardCost p + guardCost r ≤
      jumps (joinThree a b c) + 2*hammingDist (joinThree a b c) (joinThree yL yM yR) := by
  let y := joinThree yL yM yR
  let x := joinThree a b c
  have leftEnd (hp : p = 0) : x 0 ≠ y 0 := by
    subst p
    simpa only [x,y,first_join,Fin.eq_zero (Fin.last 0)] using ha
  have rightEnd (hr : r = 0) : x (Fin.last (Edges p q r)) ≠ y (Fin.last (Edges p q r)) := by
    subst r
    simpa only [x,y,last_join,Fin.eq_zero (Fin.last 0)] using hc
  have leftGuard (hp : 0 < p) :
      y (leftFlat p q r).castSucc = y (leftFlat p q r).succ ∧
        x (leftFlat p q r).succ ≠ y (leftFlat p q r).succ := by
    obtain ⟨h0,h1⟩ := left_edge_values yL yM yR hp
    refine ⟨?_,?_⟩
    · simpa only [y,h0,h1] using hfl
    · simpa only [x,y,(left_edge_values a b c hp).2,h1] using ha
  have rightGuard (hr : 0 < r) :
      y (rightFlat p q r hr).castSucc = y (rightFlat p q r hr).succ ∧
        x (rightFlat p q r hr).castSucc ≠ y (rightFlat p q r hr).castSucc := by
    obtain ⟨h0,h1⟩ := right_edge_values yL yM yR hr
    refine ⟨?_,?_⟩
    · simpa only [y,h0,h1] using hfr
    · simpa only [x,y,(right_edge_values a b c hr).1,h0] using hc
  change jumps y + guardCost p + guardCost r ≤ jumps x + 2*hammingDist x y
  by_cases hp : p = 0 <;> by_cases hr : r = 0
  · have h := both_endpoints_penalty x y (leftEnd hp) (rightEnd hr)
    simpa [guardCost,hp,hr,Nat.add_assoc] using h
  · have hpos : 0 < r := by omega
    obtain ⟨hf,he⟩ := rightGuard hpos
    have h := touched_flat_endpoint_penalty x y (rightFlat p q r hpos)
      hf (Or.inl he) (Or.inl (leftEnd hp))
    simpa [guardCost,hp,hr,Nat.add_assoc] using h
  · have hpos : 0 < p := by omega
    obtain ⟨hf,he⟩ := leftGuard hpos
    have h := touched_flat_endpoint_penalty x y (leftFlat p q r)
      hf (Or.inr he) (Or.inr (rightEnd hr))
    simpa [guardCost,hp,hr,Nat.add_assoc] using h
  · have hp' : 0 < p := by omega
    have hr' : 0 < r := by omega
    obtain ⟨hL,eL⟩ := leftGuard hp'
    obtain ⟨hR,eR⟩ := rightGuard hr'
    have distinct : leftFlat p q r ≠ rightFlat p q r hr' := by
      intro he
      have he' := congrArg Fin.val he
      change p-1 = p+1+(q+1) at he'
      omega
    have h := two_touched_flats_penalty x y (leftFlat p q r) (rightFlat p q r hr')
      distinct hL hR (Or.inr eL) (Or.inl eR)
    simpa [guardCost,hp,hr,Nat.add_assoc] using h

/-- Complement an alternating interval bounded by changing edges.
Each guard is either a physical endpoint or a flat exterior edge.
The volume cannot fall when the sum of their defect costs is larger
than the entire defect budget. -/
theorem guarded_alternating_descent {p q r : ℕ} (k d : ℕ)
    (yL : Word (p+1)) (yM : Word (q+1)) (yR : Word (r+1))
    (hl : yL (Fin.last p) = yM 0 + 1)
    (hr : yR 0 = yM (Fin.last q) + 1)
    (hfl : yL (nearLeft p) = yL (Fin.last p))
    (hfr : yR 0 = yR (nearRight r))
    (halt : ∀ i : Fin q, yM i.castSucc ≠ yM i.succ)
    (hdef : k+2*d < jumps (joinThree yL yM yR)+guardCost p+guardCost r) :
    jumps (joinThree yL (fun i => yM i+1) yR) + 2 = jumps (joinThree yL yM yR) ∧
    volume _ k d (joinThree yL yM yR) ≤
      volume _ k d (joinThree yL (fun i => yM i+1) yR) := by
  have add_one_ne (a : Fin 2) : a ≠ a+1 := by fin_cases a <;> decide
  constructor
  · simp only [jumps_joinThree,paddedJumps,jumps_complement,hl,hr]
    have h0 : yM 0 + 1 ≠ yM 0 := (add_one_ne _).symm
    have h1 := add_one_ne (yM (Fin.last q))
    simp [h1]
    omega
  · apply flip_alternating_middle k d yL yM yR hl hr halt
    intro a b c ha hc hk hd
    have := guard_penalty yL a yM b yR c hfl hfr ha hc
    omega


end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

/-- The exact local gain-loss comparison appearing in the project's R2.H2. -/
private def edgeComparison {m : ℕ} (k d : ℕ) (y : Word (m+1)) (S : Finset (Fin m)) : Prop :=
  let ball := univ.filter (fun x : Word (m+1) => hammingDist x y ≤ d)
  let hits (x : Word (m+1)) := ∑ i : Fin m,
    if i ∈ S ∧ x i.castSucc ≠ x i.succ then 1 else 0
  (ball.filter (fun x => jumps x ≤ k ∧ k+2*hits x < jumps x+S.card)).card ≤
    (ball.filter (fun x => k < jumps x ∧ jumps x+S.card ≤ k+2*hits x)).card

/-- Both directions of the relation between R2's gain-loss count and a
comparison of original volumes. -/
theorem edgeComparison_iff_volume {m : ℕ} (k d : ℕ) (y t : Word (m+1))
    (S : Finset (Fin m)) (ht : ∀ i : Fin m, t i.castSucc ≠ t i.succ ↔ i ∈ S) :
    edgeComparison k d y S ↔ volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t i) := by
  classical
  let B := univ.filter (fun x : Word (m+1) => hammingDist x y ≤ d)
  let P (x : Word (m+1)) := jumps x ≤ k
  let Q (x : Word (m+1)) := jumps (fun i => x i+t i) ≤ k
  let E : Word (m+1) ≃ Word (m+1) := ⟨fun w i => w i+t i, fun w i => w i-t i,
    fun w => by funext i; simp, fun w => by funext i; simp⟩
  have hdist (x : Word (m+1)) : hammingDist (E x) (E y) = hammingDist x y :=
    hammingDist_comp (x:=x) (y:=y) (fun i b => b+t i) (fun _ _ _ h => add_right_cancel h)
  have hbefore : volume (m+1) k d y = (B.filter P).card := by
    unfold volume
    congr 1
    ext x
    simp [B,P,and_comm]
  have hafter : (B.filter Q).card = volume (m+1) k d (fun i => y i+t i) := by
    unfold volume
    apply card_equiv E
    intro x
    change _ ↔ E x ∈ univ.filter (fun w => jumps w ≤ k ∧ hammingDist w (E y) ≤ d)
    simp only [B,Q,mem_filter,mem_univ,true_and,hdist]
    exact and_comm
  have hQ (x : Word (m+1)) : Q x ↔ jumps x+S.card ≤
      k+2*(∑ i : Fin m, if i ∈ S ∧ x i.castSucc ≠ x i.succ then 1 else 0) := by
    have he := edge_cost S t x ht
    unfold Q
    omega
  have hl (x : Word (m+1)) : jumps x ≤ k ∧
      k+2*(∑ i : Fin m, if i ∈ S ∧ x i.castSucc ≠ x i.succ then 1 else 0)<jumps x+S.card ↔
      P x ∧ ¬Q x := by rw [hQ,not_le]
  have hg (x : Word (m+1)) : k<jumps x ∧
      jumps x+S.card≤k+2*(∑ i : Fin m, if i ∈ S ∧ x i.castSucc ≠ x i.succ then 1 else 0) ↔
      ¬P x ∧ Q x := by rw [hQ]; simp [P]
  unfold edgeComparison
  simp only [hl,hg]
  rw [hbefore, ← hafter]
  change (B.filter (fun x => P x ∧ ¬Q x)).card ≤
    (B.filter (fun x => ¬P x ∧ Q x)).card ↔ (B.filter P).card ≤ (B.filter Q).card
  have hpre := card_filter_add_card_filter_not (s := B.filter P) Q
  have hpost := card_filter_add_card_filter_not (s := B.filter Q) P
  have hc : (B.filter Q).filter P = (B.filter P).filter Q := by
    ext x
    simp only [mem_filter]
    tauto
  have hl' : (B.filter P).filter (fun x => ¬Q x) = B.filter (fun x => P x ∧ ¬Q x) := filter_filter _ _ _
  have hg' : (B.filter Q).filter (fun x => ¬P x) = B.filter (fun x => ¬P x ∧ Q x) := by
    ext x
    simp only [mem_filter]
    tauto
  rw [hc,hg'] at hpost
  rw [hl'] at hpre
  omega

private abbrev N (p q r : ℕ) := (p+1)+(q+1)+r

private def leftBoundary (p q r : ℕ) : Fin (N p q r) := ⟨p, by unfold N; omega⟩

private def rightBoundary (p q r : ℕ) : Fin (N p q r) := ⟨p+1+q, by unfold N; omega⟩

private theorem boundary_values {p q r : ℕ} (a : Word (p+1)) (b : Word (q+1))
    (c : Word (r+1)) :
    joinThree a b c (leftBoundary p q r).castSucc = a (Fin.last p) ∧
      joinThree a b c (leftBoundary p q r).succ = b 0 ∧
      joinThree a b c (rightBoundary p q r).castSucc = b (Fin.last q) ∧
      joinThree a b c (rightBoundary p q r).succ = c 0 := by
  have h0 : (leftBoundary p q r).castSucc = ((Fin.last p).castAdd (q+1)).castAdd (r+1) :=
    Fin.ext rfl
  have h1 : (leftBoundary p q r).succ = ((0 : Fin (q+1)).natAdd (p+1)).castAdd (r+1) :=
    Fin.ext (by simp [leftBoundary,N])
  have h2 : (rightBoundary p q r).castSucc = ((Fin.last q).natAdd (p+1)).castAdd (r+1) :=
    Fin.ext (by simp [rightBoundary,N,Nat.add_comm])
  have h3 : (rightBoundary p q r).succ = (0 : Fin (r+1)).natAdd (p+1+(q+1)) :=
    Fin.ext (by simp [rightBoundary,N,Nat.add_assoc])
  simp only [h0,h1,h2,h3,joinThree,Fin.append_left,Fin.append_right,and_self]

/-- A volume comparison for complementing a middle block produces a
two-edge witness in R2, when both boundary edges of the center change. -/
theorem middle_R2_witness_of_volume {p q r : ℕ} (k d : ℕ)
    (yL : Word (p+1)) (yM : Word (q+1)) (yR : Word (r+1))
    (hl : yL (Fin.last p) = yM 0 + 1)
    (hr : yR 0 = yM (Fin.last q) + 1)
    (hvol : volume _ k d (joinThree yL yM yR) ≤
      volume _ k d (joinThree yL (fun i => yM i+1) yR)) :
    ∃ S : Finset (Fin (N p q r)), S.card=2 ∧
      (∀ i ∈ S, (joinThree (p:=p+1) (q:=q+1) (r:=r+1) yL yM yR) i.castSucc ≠ (joinThree (p:=p+1) (q:=q+1) (r:=r+1) yL yM yR) i.succ) ∧
      edgeComparison k d (joinThree (p:=p+1) (q:=q+1) (r:=r+1) yL yM yR) S := by
  classical
  let y := joinThree (p:=p+1) (q:=q+1) (r:=r+1) yL yM yR
  let i := leftBoundary p q r
  let j := rightBoundary p q r
  let S : Finset (Fin (N p q r)) := {i,j}
  let t : Word (N p q r+1) :=
    joinThree (p:=p+1) (q:=q+1) (r:=r+1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
  let z := joinThree yL (fun a => yM a+1) yR
  have hij : i ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    change p = p+1+q at hv
    omega
  have hcard : S.card = 2 := card_pair hij
  have htz : (fun a => y a+t a) = z := by
    funext a
    unfold y t z joinThree
    induction a using Fin.addCases with
    | left a =>
        simp only [Fin.append_left]
        induction a using Fin.addCases with
        | left a => simp
        | right a => simp
    | right a => simp
  have htj : jumps t = 2 := by
    unfold t
    rw [jumps_joinThree]
    simp [paddedJumps,adjacent_sum]
  have ht : ∀ a : Fin (N p q r), t a.castSucc ≠ t a.succ ↔ a ∈ S := by
    let A := univ.filter (fun a : Fin (N p q r) => t a.castSucc ≠ t a.succ)
    have hA : A.card = 2 := by simpa only [A,card_filter,← adjacent_sum] using htj
    have hsubset : S ⊆ A := by
      intro x hx
      have he := boundary_values (fun _ : Fin (p+1) => (0 : Fin 2))
        (fun _ : Fin (q+1) => (1 : Fin 2)) (fun _ : Fin (r+1) => (0 : Fin 2))
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, by simpa only [t,i,he.1,he.2.1] using (by decide : (0 : Fin 2) ≠ 1)⟩
      · exact mem_filter.mpr ⟨mem_univ _, by simpa only [t,j,he.2.2.1,he.2.2.2] using (by decide : (1 : Fin 2) ≠ 0)⟩
    have he := eq_of_subset_of_card_le hsubset (by omega)
    intro a
    rw [he]
    simp [A]
  refine ⟨S,hcard,?_,?_⟩
  · intro a ha
    have hv := boundary_values yL yM yR
    simp only [S,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · have h : yM 0+1 ≠ yM 0 := by generalize yM 0 = b; fin_cases b <;> decide
      simpa only [y,i,hv.1,hv.2.1,hl] using h
    · have h : yM (Fin.last q) ≠ yM (Fin.last q)+1 := by
        generalize yM (Fin.last q) = b
        fin_cases b <;> decide
      simpa only [y,j,hv.2.2.1,hv.2.2.2,hr] using h
  · change edgeComparison k d y S
    rw [edgeComparison_iff_volume k d y t S ht]
    have hi : volume (N p q r+1) k d y ≤ volume (N p q r+1) k d z :=
      hvol
    exact hi.trans (le_of_eq (congrArg (volume (N p q r+1) k d) htz.symm))

theorem guarded_R2_witness {p q r : ℕ} (k d : ℕ)
    (yL : Word (p+1)) (yM : Word (q+1)) (yR : Word (r+1))
    (hl : yL (Fin.last p) = yM 0 + 1)
    (hr : yR 0 = yM (Fin.last q) + 1)
    (hfl : yL ⟨p-1,by omega⟩ = yL (Fin.last p))
    (hfr : yR 0 = yR ⟨min 1 r,by omega⟩)
    (halt : ∀ i : Fin q, yM i.castSucc ≠ yM i.succ)
    (hdef : k+2*d < jumps (joinThree (p:=p+1) (q:=q+1) (r:=r+1) yL yM yR)+guardCost p+guardCost r) :
    ∃ S : Finset (Fin (N p q r)), S.card=2 ∧
      (∀ i ∈ S, (joinThree (p:=p+1) (q:=q+1) (r:=r+1) yL yM yR) i.castSucc ≠ (joinThree (p:=p+1) (q:=q+1) (r:=r+1) yL yM yR) i.succ) ∧
      edgeComparison k d (joinThree (p:=p+1) (q:=q+1) (r:=r+1) yL yM yR) S := by
  exact middle_R2_witness_of_volume k d yL yM yR hl hr
    (guarded_alternating_descent k d yL yM yR hl hr hfl hfr halt hdef).2


end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2 HammingBlock HammingLocal

namespace RunCounts

/-- If both physical end changes are isolated, delete both by flipping
only the two end vertices. This also covers the exceptional arrangement
with exactly two mutually close interior isolated changes. -/
theorem isolated_ends_R2_witness {m : ℕ} (k d : ℕ) (y : Word (m+5))
    (h0 : y 0 ≠ y (Fin.succ (0 : Fin (m+4))))
    (h1 : y (Fin.last (m+3)).castSucc ≠ y (Fin.last (m+4)))
    (hfl : y (1 : Fin (m+5)) = y (2 : Fin (m+5)))
    (hfr : y ⟨m+2,by omega⟩ = y ⟨m+3,by omega⟩)
    (hdef : k+2*d ≤ jumps y+3) :
    edgeComparison k d y ({0,Fin.last (m+3)} : Finset (Fin (m+4))) := by
  classical
  let L : Fin (m+4) := 0
  let R : Fin (m+4) := Fin.last (m+3)
  let B : Finset (Fin (m+5)) := {0,Fin.last (m+4)}
  let t := bitMask B
  have hlr : L ≠ R := by intro h; have v := congrArg Fin.val h; change 0=m+3 at v; omega
  have hb : (0 : Fin (m+5)) ≠ Fin.last (m+4) := by
    intro h
    have v := congrArg Fin.val h
    change 0=m+4 at v
    omega
  have ht (i : Fin (m+4)) : t i.castSucc ≠ t i.succ ↔
      i ∈ ({L,R} : Finset (Fin (m+4))) := by
    have hL : i.castSucc = (0 : Fin (m+5)) ↔ i = L := by
      change i.castSucc = L.castSucc ↔ _
      exact Fin.castSucc_inj
    have hR : i.succ = Fin.last (m+4) ↔ i = R := by
      change i.succ = R.succ ↔ _
      exact Fin.succ_inj
    have hbad₁ : i.castSucc ≠ Fin.last (m+4) := by
      intro e
      have hv := congrArg Fin.val e
      change i.val=m+4 at hv
      have := i.isLt
      omega
    have hbad₂ : i.succ ≠ (0 : Fin (m+5)) := by
      intro e
      have hv := congrArg Fin.val e
      change i.val+1=0 at hv
      omega
    simp only [t,bitMask,B,mem_insert,mem_singleton,hL,hR,hbad₁,hbad₂,false_or,or_false]
    by_cases hl : i=L
    · simp [hl,hlr]
    · by_cases hr : i=R <;> simp [hl,hr,Ne.symm hlr]
  have gain : volume (m+5) k d y ≤ volume (m+5) k d (translated t y) := by
    refine (two_edge_conditional_descent y t L R hlr h0 h1 ht ?_).2
    intro x hx hd hleave _
    have dist := distance_mask B x y
    change hammingDist x (translated t y) + 2 * _ = _ at dist
    have hB : B.card=2 := card_pair hb
    have hbmem : (0 : Fin (m+5)) ∉ ({Fin.last (m+4)} : Finset (Fin (m+5))) :=
      fun he => hb (mem_singleton.mp he)
    rw [hB] at dist
    change _ + 2 * (∑ i ∈ insert (0 : Fin (m+5)) {Fin.last (m+4)},
      if x i ≠ y i then 1 else 0) = _ at dist
    rw [sum_insert hbmem,sum_singleton] at dist
    have hm₀ : x 0 = y 0 := by
      by_contra h
      rw [if_pos h] at dist
      omega
    have hm₁ : x (Fin.last (m+4)) = y (Fin.last (m+4)) := by
      by_contra h
      rw [if_pos h] at dist
      omega
    by_contra hs
    push Not at hs
    let a : Fin (m+4) := 1
    let b : Fin (m+4) := ⟨m+2,by omega⟩
    have ha₀ : a.castSucc = L.succ := Fin.ext (by rfl)
    have ha₁ : a.succ = (2 : Fin (m+5)) := Fin.ext (by rfl)
    have hb₀ : b.castSucc = (⟨m+2,by omega⟩ : Fin (m+5)) := Fin.ext rfl
    have hb₁ : b.succ = R.castSucc := Fin.ext rfl
    have hab : a ≠ b := by
      intro h
      have v := congrArg Fin.val h
      change 1=m+2 at v
      omega
    have hf₀ : y a.castSucc = y a.succ := by rwa [ha₀,ha₁]
    have hf₁ : y b.castSucc = y b.succ := by rwa [hb₀,hb₁]
    have xbad₀ : x a.castSucc ≠ y a.castSucc := by
      rw [ha₀,← hs.1]
      change x 0 ≠ _
      exact hm₀.symm ▸ h0
    have xbad₁ : x b.succ ≠ y b.succ := by
      rw [hb₁,hs.2]
      change x (Fin.last (m+4)) ≠ _
      exact hm₁.symm ▸ h1.symm
    have hp := two_touched_flats_penalty x y a b hab hf₀ hf₁ (Or.inl xbad₀) (Or.inr xbad₁)
    omega
  exact (edgeComparison_iff_volume k d y t _ ht).2 gain


end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2 HammingLocal

namespace RunCounts

private def changesAt {n : ℕ} (y : Word (n+1)) (i : ℕ) : Prop :=
  ∃ j : Fin n, j.val=i ∧ y j.castSucc ≠ y j.succ

theorem changesAt_iff {n : ℕ} (y : Word (n+1)) (i : Fin n) :
    changesAt y i.val ↔ y i.castSucc ≠ y i.succ := by
  constructor
  · rintro ⟨j,h,hj⟩
    obtain rfl : j = i := Fin.ext h
    exact hj
  · exact fun h => ⟨i,rfl,h⟩

private theorem changesAt_pair {n i : ℕ} (y : Word (n+1))
    (u v : Fin (n+1)) (hu : u.val=i) (hv : v.val=i+1) :
    changesAt y i ↔ y u ≠ y v := by
  let j : Fin n := ⟨i,by have := v.isLt; omega⟩
  have hu' : j.castSucc = u := Fin.ext hu.symm
  have hv' : j.succ = v := Fin.ext hv.symm
  simpa only [hu',hv'] using changesAt_iff y j

private theorem maximal_interval (E : ℕ → Prop) (n : ℕ)
    (bound : ∀ i, E i → i < n) (adj : ∃ a, E a ∧ E (a+1)) :
    ∃ a b : ℕ, a < b ∧ b < n ∧ (∀ i, a ≤ i → i ≤ b → E i) ∧
      (0 < a → ¬ E (a-1)) ∧ ¬ E (b+1) := by
  classical
  obtain ⟨s,hs,hs'⟩ := adj
  let L := (range n).filter fun a => a ≤ s ∧ ∀ i, a ≤ i → i ≤ s+1 → E i
  have hL : L.Nonempty := by
    refine ⟨s, mem_filter.mpr ⟨mem_range.mpr (bound s hs), le_rfl, ?_⟩⟩
    intro i h₀ h₁
    have he : i=s ∨ i=s+1 := by omega
    rcases he with rfl | rfl <;> assumption
  let a := L.min' hL
  obtain ⟨_,has,hspan⟩ := mem_filter.mp (min'_mem L hL)
  let R := (range n).filter fun b => s+1 ≤ b ∧ ∀ i, a ≤ i → i ≤ b → E i
  have hR : R.Nonempty := ⟨s+1, mem_filter.mpr ⟨mem_range.mpr (bound _ hs'),le_rfl,hspan⟩⟩
  let b := R.max' hR
  obtain ⟨hbn,hsb,hfull⟩ := mem_filter.mp (max'_mem R hR)
  refine ⟨a,b,by omega,mem_range.mp hbn,hfull,?_ ,?_⟩
  · intro ha hleft
    have hmem : a-1 ∈ L := by
      refine mem_filter.mpr ⟨mem_range.mpr (bound _ hleft), by omega, ?_⟩
      intro i hi he
      by_cases hil : i=a-1
      · rwa [hil]
      · exact hspan i (by omega) he
    have hlo := min'_le L _ hmem
    change a ≤ a-1 at hlo
    omega
  · intro hright
    have hmem : b+1 ∈ R := by
      refine mem_filter.mpr ⟨mem_range.mpr (bound _ hright), by omega, ?_⟩
      intro i hi he
      by_cases hir : i=b+1
      · rwa [hir]
      · exact hfull i hi (by omega)
    have hhi := le_max' R _ hmem
    change b+1 ≤ b at hhi
    omega

private def PairWitness {n : ℕ} (k d : ℕ) (y : Word (n+1)) : Prop :=
  ∃ S : Finset (Fin n), S.card=2 ∧
    (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ edgeComparison k d y S

private theorem witness_of_interval {n a b : ℕ} (k d : ℕ) (y : Word (n+1))
    (hab : a < b) (hbn : b < n) (hfull : ∀ i, a ≤ i → i ≤ b → changesAt y i)
    (hl : 0 < a → ¬ changesAt y (a-1)) (hr : ¬ changesAt y (b+1))
    (hend : 0 < a ∨ b+1 < n)
    (hdef : k+2*d ≤ jumps y+2 ∨ (0 < a ∧ b+1 < n ∧ k+2*d ≤ jumps y+3)) :
    PairWitness k d y := by
  obtain ⟨m, hm⟩ : ∃ m, b=a+1+m := ⟨b-a-1,by omega⟩
  subst b
  obtain ⟨r, hn⟩ : ∃ r, n=a+1+(m+1)+r := ⟨n-(a+1+(m+1)),by omega⟩
  subst n
  let xL (i : Fin (a+1)) := y ((i.castAdd (m+1)).castAdd (r+1))
  let xM (i : Fin (m+1)) := y ((i.natAdd (a+1)).castAdd (r+1))
  let xR (i : Fin (r+1)) := y (i.natAdd (a+1+(m+1)))
  have hjoin : joinThree (p:=a+1) (q:=m+1) (r:=r+1) xL xM xR = y :=
    (joinEquiv (a+1) (m+1) (r+1)).apply_symm_apply y
  have other (u v : Fin 2) (he : u ≠ v) : u = v+1 := by
    fin_cases u <;> fin_cases v <;> first | decide | exact (he rfl).elim
  have hleft : xL (Fin.last a) = xM 0+1 := by
    apply other
    exact (changesAt_pair y _ _ rfl (by simp)).1 (hfull a le_rfl (by omega))
  have hright : xR 0 = xM (Fin.last m)+1 := by
    apply other
    apply Ne.symm
    exact (changesAt_pair y _ _ (by simp [Nat.add_comm]) (by simp [Nat.add_assoc])).1
      (hfull (a+1+m) (by omega) le_rfl)
  have hfleft : xL ⟨a-1,by omega⟩ = xL (Fin.last a) := by
    by_cases ha : a=0
    · subst a
      have hs : (⟨0-1,by omega⟩ : Fin (0+1)) = Fin.last 0 := Fin.ext rfl
      rw [hs]
    · by_contra hne
      apply hl (by omega)
      exact (changesAt_pair y _ _ rfl (by simp; omega)).2 hne
  have hfright : xR 0 = xR ⟨min 1 r,by omega⟩ := by
    by_cases h : r=0
    · subst r
      have hs : (0 : Fin (0+1)) = ⟨min 1 0,by omega⟩ := Fin.ext rfl
      rw [hs]
    · by_contra hne
      apply hr
      exact (changesAt_pair y _ _ (by simp [Nat.add_assoc])
        (by simp; omega)).2 hne
  have halt (i : Fin m) : xM i.castSucc ≠ xM i.succ := by
    have hh := i.isLt
    exact (changesAt_pair y _ _ (by simp [Nat.add_comm]) (by simp; omega)).1
      (hfull (i.val+(a+1)) (by omega) (by omega))
  have hbound : k+2*d < jumps (joinThree xL xM xR)+guardCost a+guardCost r := by
    rw [hjoin]
    unfold guardCost
    rcases hdef with hsmall | ⟨ha,hb,hthree⟩
    · split <;> split <;> omega
    · simp only [if_neg (by omega : a ≠ 0), if_neg (by omega : r ≠ 0)]
      omega
  rw [← hjoin]
  exact guarded_R2_witness k d xL xM xR hleft hright hfleft hfright halt hbound

theorem nonalternating_adjacent_witness {n : ℕ} (k d : ℕ) (y : Word (n+1))
    (hadj : ∃ a, changesAt y a ∧ changesAt y (a+1))
    (hflat : ∃ a, a < n ∧ ¬changesAt y a)
    (hdef : k+2*d ≤ jumps y+2) : PairWitness k d y := by
  obtain ⟨a,b,hab,hbn,hfull,hl,hr⟩ := maximal_interval (changesAt y) n
    (fun i ⟨j,he,_⟩ => he ▸ j.isLt) hadj
  apply witness_of_interval k d y hab hbn hfull hl hr _ (Or.inl hdef)
  obtain ⟨j,hjn,hj⟩ := hflat
  by_contra! hn
  exact hj (hfull j (by omega) (by omega))

private theorem far_isolated_witness {n : ℕ} (k d : ℕ) (y : Word (n+1))
    (noadj : ∀ a, ¬(changesAt y a ∧ changesAt y (a+1)))
    (i j : Fin n) (hi : changesAt y i.val) (hj : changesAt y j.val)
    (hi0 : 0 < i.val) (hjn : j.val+1 < n) (hsep : i.val+2 < j.val)
    (hdef : k+2*d ≤ jumps y+3) : PairWitness k d y := by
  let a : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
  let b : Fin n := ⟨i.val+1,by have := j.isLt; omega⟩
  let c : Fin n := ⟨j.val-1,by omega⟩
  let e : Fin n := ⟨j.val+1,hjn⟩
  have ha : a.succ=i.castSucc := Fin.ext (by change i.val-1+1=i.val; omega)
  have hb : b.castSucc=i.succ := Fin.ext rfl
  have hc : c.succ=j.castSucc := Fin.ext (by change j.val-1+1=j.val; omega)
  have he : e.castSucc=j.succ := Fin.ext rfl
  have prevFlat (u : Fin n) (h0 : 0 < u.val) (h : changesAt y u.val) :
      ¬changesAt y (u.val-1) := by
    intro hu
    exact noadj (u.val-1) ⟨hu,by rw [show u.val-1+1=u.val by omega]; exact h⟩
  have hfa : y a.castSucc = y a.succ := by
    by_contra hh
    exact prevFlat i hi0 hi ((changesAt_iff y a).2 hh)
  have hfb : y b.castSucc = y b.succ := by
    by_contra hh
    exact noadj i.val ⟨hi,(changesAt_iff y b).2 hh⟩
  have hfc : y c.castSucc = y c.succ := by
    by_contra hh
    exact prevFlat j (by omega) hj ((changesAt_iff y c).2 hh)
  have hfe : y e.castSucc = y e.succ := by
    by_contra hh
    exact noadj j.val ⟨hj,(changesAt_iff y e).2 hh⟩
  have hiy := (changesAt_iff y i).1 hi
  have hjy := (changesAt_iff y j).1 hj
  obtain ⟨t, ht, _, hv⟩ := isolated_pair_descent y a i b c j e ha hb hc he hsep
    hfa hfb hfc hfe hiy hjy hdef
  have hij : i ≠ j := fun hh => by have := congrArg Fin.val hh; omega
  refine ⟨{i,j},card_pair hij,?_,(edgeComparison_iff_volume k d y t _ ht).2 hv⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact hiy
  · obtain rfl := mem_singleton.mp hz
    exact hjy

theorem isolated_changes_witness {n : ℕ} (k d : ℕ) (y : Word (n+1))
    (noadj : ∀ a, ¬(changesAt y a ∧ changesAt y (a+1)))
    (hj : 4 ≤ jumps y) (hdef : k+2*d ≤ jumps y+3) :
    PairWitness k d y := by
  classical
  let C := univ.filter (fun i : Fin n => y i.castSucc ≠ y i.succ)
  have hC : C.card = jumps y := by rw [adjacent_sum]; exact card_filter _ _
  have hn : 4 ≤ n := by have h := card_le_univ C; rw [Fintype.card_fin,hC] at h; omega
  obtain ⟨m,he⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
  subst n
  let L : Fin (m+4) := 0
  let R : Fin (m+4) := Fin.last (m+3)
  let Z : Finset (Fin (m+4)) := {L,R}
  let I := C \ Z
  have bounds (i : Fin (m+4)) (hi : i ∈ I) :
      0 < i.val ∧ i.val+1 < m+4 ∧ changesAt y i.val := by
    obtain ⟨hic,hiz⟩ := mem_sdiff.mp hi
    have hi0 : i ≠ L := fun hh => hiz (mem_insert.mpr (Or.inl hh))
    have hiR : i ≠ R := fun hh => hiz (mem_insert.mpr (Or.inr (mem_singleton.mpr hh)))
    exact ⟨by
      by_contra h
      exact hi0 (Fin.ext (by change i.val=0; omega)),
      by
        by_contra h
        exact hiR (Fin.ext (by change i.val=m+3; have := i.isLt; omega)),
      (changesAt_iff y i).2 (mem_filter.mp hic).2⟩
  by_cases hfar : ∃ i ∈ I, ∃ j ∈ I, i.val+2 < j.val
  · obtain ⟨i,hi,j,hj',hij⟩ := hfar
    obtain ⟨hi0,_,hic⟩ := bounds i hi
    obtain ⟨_,hjn,hjc⟩ := bounds j hj'
    exact far_isolated_witness k d y noadj i j hic hjc hi0 hjn hij hdef
  · push Not at hfar
    have hIlo : 2 ≤ I.card := by
      have hh := card_le_card_sdiff_add_card (s:=C) (t:=Z)
      change C.card ≤ I.card + Z.card at hh
      have hz : Z.card ≤ 2 := card_le_two
      rw [hC] at hh
      omega
    have hsep (i j : Fin (m+4)) (hi : i ∈ I) (hj : j ∈ I) (hij : i.val < j.val) :
        j.val=i.val+2 := by
      have hhi := hfar i hi j hj
      have hnot : j.val ≠ i.val+1 := by
        intro he
        exact noadj i.val ⟨(bounds i hi).2.2,he ▸ (bounds j hj).2.2⟩
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < I.card)
    have hcover (i j : Fin (m+4)) (hi : i ∈ I) (hj : j ∈ I) (hij : i.val < j.val) :
        I ⊆ {i,j} := by
      intro z hz
      have hdiff := hsep i j hi hj hij
      have hz₁ : z.val=i.val ∨ z.val=j.val := by
        rcases lt_trichotomy z.val i.val with hlo | heq | hhi
        · have := hsep z i hz hi hlo
          have := hsep z j hz hj (by omega)
          omega
        · omega
        · have := hsep i z hi hz hhi
          omega
      exact mem_insert.mpr (hz₁.imp Fin.ext (fun he => mem_singleton.mpr (Fin.ext he)))
    have hIhi : I.card ≤ 2 := by
      have hd : a.val ≠ b.val := fun hh => hab (Fin.ext hh)
      rcases lt_or_gt_of_ne hd with hh | hh
      · exact (card_le_card (hcover a b ha hb hh)).trans card_le_two
      · exact (card_le_card (hcover b a hb ha hh)).trans card_le_two
    have hZ : (C ∩ Z).card≥2 := by
      have hsum := card_sdiff_add_card_inter C Z
      change I.card + (C ∩ Z).card=C.card at hsum
      rw [hC] at hsum
      omega
    have hsubset : Z ⊆ C := by
      have hz := eq_of_subset_of_card_le (inter_subset_right : C ∩ Z ⊆ Z)
        (card_le_two.trans hZ)
      exact hz ▸ (inter_subset_left : C ∩ Z ⊆ C)
    have h0 : changesAt y 0 :=
      (changesAt_iff y L).2 (mem_filter.mp (hsubset (mem_insert_self _ _))).2
    have hend : changesAt y (m+3) :=
      (changesAt_iff y R).2 (mem_filter.mp (hsubset (mem_insert_of_mem (mem_singleton_self R)))).2
    have y0 : y 0 ≠ y (Fin.succ (0 : Fin (m+4))) := (changesAt_iff y L).1 h0
    have y1 : y (Fin.last (m+3)).castSucc ≠ y (Fin.last (m+4)) :=
      (changesAt_iff y R).1 hend
    have hf₀ : y (1 : Fin (m+5)) = y (2 : Fin (m+5)) := by
      by_contra hh
      exact noadj 0 ⟨h0,(changesAt_pair y _ _ rfl rfl).2 hh⟩
    have hf₁ : y ⟨m+2,by omega⟩ = y ⟨m+3,by omega⟩ := by
      by_contra hh
      exact noadj (m+2) ⟨(changesAt_pair y _ _ rfl rfl).2 hh,hend⟩
    have hne : L ≠ R := fun h => by have hv := congrArg Fin.val h; change 0=m+3 at hv; omega
    refine ⟨{L,R},card_pair hne,?_,isolated_ends_R2_witness k d y y0 y1 hf₀ hf₁ hdef⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact y0
    · obtain rfl := mem_singleton.mp hi
      exact y1

theorem near_defect_two_nonalternating {n : ℕ} (k d : ℕ) (y : Word (n+1))
    (hflat : ∃ a, a < n ∧ ¬changesAt y a) (hj : 4 ≤ jumps y)
    (hdef : k+2*d ≤ jumps y+2) : PairWitness k d y := by
  classical
  by_cases hadj : ∃ a, changesAt y a ∧ changesAt y (a+1)
  · exact nonalternating_adjacent_witness k d y hadj hflat hdef
  · push Not at hadj
    exact isolated_changes_witness k d y (fun a ha => hadj a ha.1 ha.2) hj (by omega)




end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

private def single (a : Fin 2) : Word 1 := fun _ => a

private theorem flip_bit_twice (a : Fin 2) : a+1+1=a := by fin_cases a <;> decide
private theorem flip_bit_distinct (a : Fin 2) : a+1 ≠ a := by fin_cases a <;> decide

private def singleEquiv (a : Fin 2) : Fin 2 ≃ Word 1 where
  toFun e := single (a+e)
  invFun w := w 0-a
  left_inv e := by simp [single]
  right_inv w := by
    funext i
    rw [Fin.eq_zero i]
    simp [single]

private theorem single_dist (a b : Fin 2) :
    hammingDist (single a) (single b) = if a ≠ b then 1 else 0 := by
  rw [hammingDist,card_filter]
  by_cases h : a=b <;> simp [single,h]

private theorem no_single_jumps (a : Fin 2) : jumps (single a) = 0 := by
  rw [adjacent_sum (m:=0)]
  simp

private theorem volume_ends {m : ℕ} (k d : ℕ) (a c : Fin 2) (y : Word (m+1))
    (hd : 2 ≤ d) :
    volume _ k d (joinThree (single a) y (single c)) =
      fixedVolume a c k d y +
      fixedVolume a (c+1) k (d-1) y +
      fixedVolume (a+1) c k (d-1) y +
      fixedVolume (a+1) (c+1) k (d-2) y := by
  rw [volume_partition (p:=0) (q:=m) (r:=0)]
  rw [← (singleEquiv a).sum_comp]
  simp only [Fin.sum_univ_two,singleEquiv]
  rw [← (singleEquiv c).sum_comp, ← (singleEquiv c).sum_comp]
  simp only [Fin.sum_univ_two,singleEquiv]
  have h1 : 1 ≤ d := by omega
  simp [outsideVolume,no_single_jumps,single_dist,single,h1,hd,add_assoc]

private theorem odd_middle_count {m k d : ℕ} (hn : m+1=2*d+1) (y : Word (m+1)) :
    2 * volume (m+1) k d y = (univ.filter (fun x : Word (m+1) => jumps x ≤ k)).card := by
  classical
  let A := univ.filter (fun x : Word (m+1) => jumps x ≤ k)
  let flip (x : Word (m+1)) : Word (m+1) := fun i => x i+1
  have invol (x : Word (m+1)) : flip (flip x) = x := funext fun i => flip_bit_twice (x i)
  let E : Word (m+1) ≃ Word (m+1) := ⟨flip,flip,invol,invol⟩
  have equiv : (A.filter (fun x => hammingDist x y ≤ d)).card =
      (A.filter (fun x => ¬hammingDist x y ≤ d)).card := by
    apply card_equiv E
    intro x
    change _ ↔ flip x ∈ _
    have ha : hammingDist x y + hammingDist (flip x) y = m+1 := by
      have h (v w : Fin 2) : (v+1 ≠ w) ↔ ¬(v ≠ w) := by
        fin_cases v <;> fin_cases w <;> decide
      simp only [hammingDist,flip,h]
      simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin (m+1))))
        (fun i => x i ≠ y i)
    simp only [A,mem_filter,mem_univ,true_and]
    have hJ : jumps (flip x)=jumps x := jumps_complement x
    rw [hJ]
    exact and_congr_right (fun _ => by omega)
  have total := card_filter_add_card_filter_not (s:=A) (fun x => hammingDist x y ≤ d)
  have hv : volume (m+1) k d y = (A.filter (fun x => hammingDist x y ≤ d)).card := by
    simp [A,volume,filter_filter]
  change 2 * volume (m+1) k d y = A.card
  rw [hv,two_mul]
  exact (congrArg (fun c : ℕ => (A.filter (fun x => hammingDist x y ≤ d)).card + c) equiv).trans total

/-- For an entirely alternating center, deleting the first and last
change does not decrease volume throughout the original radius range. -/
theorem alternating_whole_volume {m : ℕ} (k d : ℕ)
    (a c : Fin 2) (y : Word (m+1))
    (ha : a=y 0+1) (hc : c=y (Fin.last m)+1)
    (halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ)
    (hd : 2*d < m+3) :
    volume _ k d (joinThree (single a) y (single c)) ≤ 
      volume _ k d (joinThree (single a) (fun i => y i+1) (single c)) := by
  let z : Word (m+1) := fun i => y i+1
  have hAlt (i : Fin m) : z i.castSucc ≠ z i.succ :=
    fun h => halt i (add_right_cancel h)
  by_cases hs : d < 2
  · apply flip_alternating_middle k d (single a) y (single c) ha hc halt
    intro u v w hu hw _ hdist
    rw [hamming_joinThree] at hdist
    have hu1 : hammingDist u (single a) = 1 := by
      rw [show u=single (u 0) from funext fun i => congrArg u (Fin.eq_zero i)]
      simpa [single_dist,single] using hu
    have hw1 : hammingDist w (single c) = 1 := by
      rw [show w=single (w 0) from funext fun i => congrArg w (Fin.eq_zero i)]
      simpa [single_dist,single] using hw
    omega
  by_cases hm : m+3=2*d+1
  · have hold := odd_middle_count (m:=1+(m+1)) (k:=k) (d:=d) (by omega)
      (joinThree (p:=1) (q:=m+1) (r:=1) (single a) y (single c))
    have hnew := odd_middle_count (m:=1+(m+1)) (k:=k) (d:=d) (by omega)
      (joinThree (p:=1) (q:=m+1) (r:=1) (single a) z (single c))
    change volume (1+(m+1)+1) k d (joinThree (p:=1) (q:=m+1) (r:=1) (single a) y (single c)) ≤ 
      volume (1+(m+1)+1) k d (joinThree (p:=1) (q:=m+1) (r:=1) (single a) z (single c))
    omega
  have hn : 2*d ≤ m+1 := by omega
  change volume _ k d (joinThree (single a) y (single c)) ≤ 
    volume _ k d (joinThree (single a) z (single c))
  rw [volume_ends k d a c y (by omega), volume_ends k d a c z (by omega)]
  have ha' : a+1=y 0 := by rw [ha,flip_bit_twice]
  have hc' : c+1=y (Fin.last m) := by rw [hc,flip_bit_twice]
  have hmixL : fixedVolume (a+1) c k (d-1) y = fixedVolume (a+1) c k (d-1) z := by
    rw [ha',hc]
    have h := alternating_one_matching_pad k (d-1) y 0 1 (by decide) halt
    simpa only [zero_add,z,add_comm (1 : Fin 2)] using h
  have hmixR : fixedVolume a (c+1) k (d-1) y = fixedVolume a (c+1) k (d-1) z := by
    rw [ha,hc']
    have h := alternating_one_matching_pad k (d-1) y 1 0 (by decide) halt
    simpa only [zero_add,z,add_comm (1 : Fin 2)] using h
  rw [hmixL,hmixR]
  have ho : fixedVolume a c k d y = paddedOld m (m+2-k) d := by
    rw [ha,hc,count_opposite_pads k d y halt]
    rfl
  have hnew : fixedVolume a c k d z = paddedNew m (m+2-k) d := by
    rw [ha,hc]
    change fixedVolume (z 0) (z (Fin.last m)) k d z = _
    rw [count_matching_pads k d z hAlt]
    rfl
  have hol : fixedVolume (a+1) (c+1) k (d-2) y = paddedNew m (m+2-k) (d-2) := by
    rw [ha',hc',count_matching_pads k (d-2) y halt]
    rfl
  have hnl : fixedVolume (a+1) (c+1) k (d-2) z = paddedOld m (m+2-k) (d-2) := by
    have hz0 : z 0+1=y 0 := flip_bit_twice _
    have hz1 : z (Fin.last m)+1=y (Fin.last m) := flip_bit_twice _
    rw [ha',hc',← hz0,← hz1,count_opposite_pads k (d-2) z hAlt]
    rfl
  rw [ho,hnew,hol,hnl]
  have hgap := padded_gap_nondecreasing m (m+2-k) (d-2) d (by omega) hn
  omega


end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

theorem completely_alternating_witness {n : ℕ} (k d : ℕ) (y : Word (n+1))
    (hn : 2≤n) (hd : 2*d<n+1) (halt : ∀ i : Fin n, y i.castSucc ≠ y i.succ) :
    PairWitness k d y := by
  obtain ⟨m,hm⟩ : ∃ m, n=1+(m+1) := ⟨n-2,by omega⟩
  subst n
  let a := y 0
  let c := y (Fin.last (1+(m+1)))
  let u : Word (m+1) := fun i => y ((i.natAdd 1).castAdd 1)
  let xL : Word 1 := fun _ => a
  let xR : Word 1 := fun _ => c
  have hjoin : joinThree (p:=1) (q:=m+1) (r:=1) xL u xR=y := by
    have hid := (joinEquiv 1 (m+1) 1).apply_symm_apply y
    change joinThree (p:=1) (q:=m+1) (r:=1)
      (fun i : Fin 1 => y ((i.castAdd (m+1)).castAdd 1)) u
      (fun i : Fin 1 => y (i.natAdd (1+(m+1)))) = y at hid
    rw [← hid]
    congr 1
    · funext j
      rw [Fin.eq_zero j]
      rfl
    · funext j
      rw [Fin.eq_zero j]
      rfl
  have aux (a b : Fin 2) (h : a ≠ b) : a=b+1 := by
    fin_cases a <;> fin_cases b <;> first | decide | exact (h rfl).elim
  have ha : a=u 0+1 := by
    apply aux
    exact halt 0
  have hc : c=u (Fin.last m)+1 := by
    apply aux
    exact (halt (Fin.last (1+m))).symm
  have hAlt (i : Fin m) : u i.castSucc ≠ u i.succ := by
    let e : Fin (1+(m+1)) := ⟨i.val+1,by have := i.isLt; omega⟩
    have h0 : e.castSucc = ((i.castSucc.natAdd 1).castAdd 1) := Fin.ext (by simp [e,Nat.add_comm])
    have h1 : e.succ = ((i.succ.natAdd 1).castAdd 1) := Fin.ext (by simp [e]; omega)
    simpa only [u,h0,h1] using halt e
  have hv := alternating_whole_volume k d a c u ha hc hAlt (by omega)
  have h := middle_R2_witness_of_volume k d xL u xR ha hc hv
  rw [← hjoin]
  exact h

/-- This is precisely the R2.H2 local selection on the whole region
whose center can lose at most two units to the defect budget. -/
theorem near_defect_two_witness {n : ℕ} (k d : ℕ) (y : Word (n+1))
    (hd : 2*d<n+1) (hj : 4≤jumps y)
    (hdef : k+2*d≤jumps y+2) : PairWitness k d y := by
  classical
  by_cases h : ∀ i : Fin n, y i.castSucc ≠ y i.succ
  · have hn : jumps y=n := by simp [adjacent_sum,h]
    exact completely_alternating_witness k d y (by omega) hd h
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact near_defect_two_nonalternating k d y
      ⟨i.val,i.isLt,fun he => ((changesAt_iff y i).1 he) hi⟩ hj hdef


end RunCounts
end

section
open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

namespace RunCounts

private def appendEquiv (p q : ℕ) : Word p × Word q ≃ Word (p+q) where
  toFun ab := Fin.append ab.1 ab.2
  invFun x := (fun i => x (i.castAdd q), fun i => x (i.natAdd p))
  left_inv := by
    rintro ⟨a,b⟩
    simp
  right_inv := by
    intro x
    exact Fin.append_castAdd_natAdd

private def swapEquiv (p q : ℕ) : Word (p+q) ≃ Word (q+p) :=
  (appendEquiv p q).symm.trans ((Equiv.prodComm _ _).trans (appendEquiv q p))

private theorem swap_append {p q : ℕ} (a : Word p) (b : Word q) :
    swapEquiv p q (Fin.append a b) = Fin.append b a := by
  change swapEquiv p q (appendEquiv p q (a,b)) = _
  simp [swapEquiv,appendEquiv]

private def circularJumps {n : ℕ} (x : Word (n+1)) : ℕ :=
  jumps x + (if x 0 ≠ x (Fin.last n) then 1 else 0)

private theorem cutoff_even {n k : ℕ} (x : Word (n+1)) (hk : k%2=0) :
    jumps x ≤ k ↔ circularJumps x ≤ k := by
  have hp := jumps_mod_two x
  by_cases h : x 0 = x (Fin.last n) <;> simp [circularJumps,h] at hp ⊢
  omega

private theorem append_first {p q : ℕ} (a : Word (p+1)) (b : Word (q+1)) :
    Fin.append a b 0 = a 0 := by
  have h : (0 : Fin (p+1+(q+1))) = (0 : Fin (p+1)).castAdd (q+1) := Fin.ext rfl
  rw [h,Fin.append_left]

private theorem append_last {p q : ℕ} (a : Word (p+1)) (b : Word (q+1)) :
    Fin.append a b (Fin.last (p+1+q)) = b (Fin.last q) := by
  have h : Fin.last (p+1+q) = (Fin.last q).natAdd (p+1) := Fin.ext rfl
  rw [h,Fin.append_right]

private abbrev appendNonempty {p q : ℕ} (a : Word (p+1)) (b : Word (q+1)) :
    Word ((p+1+q)+1) := Fin.append (m:=p+1) (n:=q+1) a b

private theorem circular_swap {p q : ℕ} (a : Word (p+1)) (b : Word (q+1)) :
    circularJumps (appendNonempty a b) = circularJumps (appendNonempty b a) := by
  simp only [appendNonempty,circularJumps,jumps_append,append_first,append_last]
  have h1 : (if b (Fin.last q) ≠ a 0 then 1 else 0 : ℕ) =
      (if a 0 ≠ b (Fin.last q) then 1 else 0) := if_congr ne_comm rfl rfl
  have h2 : (if b 0 ≠ a (Fin.last p) then 1 else 0 : ℕ) =
      (if a (Fin.last p) ≠ b 0 then 1 else 0) := if_congr ne_comm rfl rfl
  rw [h1,h2]
  ac_rfl

theorem even_volume_swap {p q : ℕ} (k d : ℕ) (hk : k%2=0)
    (a : Word (p+1)) (b : Word (q+1)) :
    volume (p+1+(q+1)) k d (Fin.append a b) =
    volume (q+1+(p+1)) k d (Fin.append b a) := by
  unfold volume
  apply card_equiv (swapEquiv (p+1) (q+1))
  intro x
  obtain ⟨⟨u,v⟩,rfl⟩ := (appendEquiv (p+1) (q+1)).surjective x
  change Fin.append u v ∈ _ ↔ swapEquiv _ _ (Fin.append u v) ∈ _
  simp only [swap_append,mem_filter,mem_univ,true_and,hamming_append,cutoff_even _ hk,
    circular_swap u v, Nat.add_comm (hammingDist u a) (hammingDist v b)]



private def leftEdge {p q : ℕ} (i : Fin p) : Fin (p+1+q) := ⟨i.val,by have := i.isLt; omega⟩

private def rightEdge {p q : ℕ} (i : Fin q) : Fin (p+1+q) := i.natAdd (p+1)

private def splitEdge (p q : ℕ) : Fin (p+1+q) := ⟨p,by omega⟩

private def edgeChange {n : ℕ} (x : Word (n+1)) (i : Fin n) : Prop :=
  x i.castSucc ≠ x i.succ

private theorem left_change {p q : ℕ} (a : Word (p+1)) (b : Word (q+1)) (i : Fin p) :
    edgeChange (appendNonempty a b) (leftEdge (q:=q) i) ↔ edgeChange a i := by
  unfold edgeChange
  have hs : (leftEdge (q:=q) i).castSucc = i.castSucc.castAdd (q+1) := Fin.ext rfl
  have ht : (leftEdge (q:=q) i).succ = i.succ.castAdd (q+1) := Fin.ext rfl
  simp only [appendNonempty,hs,ht,Fin.append_left,Fin.append_left]

private theorem right_change {p q : ℕ} (a : Word (p+1)) (b : Word (q+1)) (i : Fin q) :
    edgeChange (appendNonempty a b) (rightEdge (p:=p) i) ↔ edgeChange b i := by
  unfold edgeChange
  have hs : (rightEdge (p:=p) i).castSucc = i.castSucc.natAdd (p+1) := Fin.ext rfl
  have ht : (rightEdge (p:=p) i).succ = i.succ.natAdd (p+1) := Fin.ext (by simp [rightEdge]; omega)
  simp only [appendNonempty,hs,ht,Fin.append_right,Fin.append_right]

private theorem split_change {p q : ℕ} (a : Word (p+1)) (b : Word (q+1)) :
    edgeChange (appendNonempty a b) (splitEdge p q) ↔ a (Fin.last p) ≠ b 0 := by
  unfold edgeChange
  have hs : (splitEdge p q).castSucc = (Fin.last p).castAdd (q+1) := Fin.ext rfl
  have ht : (splitEdge p q).succ = (0 : Fin (q+1)).natAdd (p+1) := Fin.ext rfl
  simp only [appendNonempty,hs,ht,Fin.append_left,Fin.append_right]

private theorem append_containment {p q : ℕ}
    (a u : Word (p+1)) (b v : Word (q+1))
    (ha : ∀ i, edgeChange u i → edgeChange a i)
    (hb : ∀ i, edgeChange v i → edgeChange b i)
    (hs : u (Fin.last p) = v 0) :
    ∀ i, edgeChange (appendNonempty u v) i → edgeChange (appendNonempty a b) i := by
  intro i hi
  by_cases hp : i.val < p
  · let j : Fin p := ⟨i.val,hp⟩
    have he : i = leftEdge (q:=q) j := Fin.ext rfl
    rw [he] at hi ⊢
    exact (left_change a b j).2 (ha j ((left_change u v j).1 hi))
  by_cases he : i.val = p
  · have hpos : i = splitEdge p q := Fin.ext he
    rw [hpos] at hi
    exact False.elim (((split_change u v).1 hi) hs)
  · let j : Fin q := ⟨i.val-(p+1),by have := i.isLt; omega⟩
    have hpos : i = rightEdge (p:=p) j := Fin.ext (by simp [rightEdge,j]; omega)
    rw [hpos] at hi ⊢
    exact (right_change a b j).2 (hb j ((right_change u v j).1 hi))

private theorem append_add {p q : ℕ} (a u : Word p) (b v : Word q) :
    Fin.append (fun i => a i+u i) (fun i => b i+v i) =
      fun i => Fin.append a b i + Fin.append u v i := by
  funext i
  induction i using Fin.addCases <;> simp

private def ShortWitness {n : ℕ} (k d : ℕ) (y : Word (n+1)) : Prop :=
  ∃ S : Finset (Fin n), 0<S.card ∧ S.card≤2 ∧
    (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ edgeComparison k d y S

private theorem PairWitness.short {n k d : ℕ} {y : Word (n+1)}
    (h : PairWitness k d y) : ShortWitness k d y := by
  obtain ⟨S,hS,he,hc⟩ := h
  exact ⟨S,by omega,by omega,he,hc⟩

private theorem jumps_change_card {n : ℕ} (t : Word (n+1)) (S : Finset (Fin n))
    (h : ∀ i, edgeChange t i ↔ i ∈ S) :
    jumps t = S.card := by
  classical
  have he : univ.filter (edgeChange t) = S := by
    ext i
    simp [h i]
  rw [←he,card_filter,adjacent_sum]
  exact sum_congr rfl (fun i _ => if_congr Iff.rfl rfl rfl)

theorem even_near_three_flat {p q : ℕ} (k d : ℕ) (hk : k%2=0)
    (a : Word (p+1)) (b : Word (q+1))
    (hflat : a (Fin.last p) = b 0) (hclose : a 0 ≠ b (Fin.last q))
    (hd : 2*d < p+1+(q+1)) (hj : 4≤jumps (appendNonempty a b))
    (hdef : k+2*d ≤ jumps (appendNonempty a b)+3) :
    ShortWitness k d (appendNonempty a b) := by
  classical
  have hincrease : jumps (appendNonempty b a) = jumps (appendNonempty a b)+1 := by
    simp [jumps_append,hflat,Ne.symm hclose,Nat.add_comm]
  obtain ⟨S,hcard,hsub,hcomp⟩ := near_defect_two_witness k d (appendNonempty b a) (by omega)
    (by omega) (by omega)
  obtain ⟨t,ht⟩ := realize_edges S
  obtain ⟨⟨v,u⟩,rfl⟩ := (appendEquiv (q+1) (p+1)).surjective t
  change ∀ i, edgeChange (appendNonempty v u) i ↔ i ∈ S at ht
  have hjt : jumps (appendNonempty v u) = 2 := (jumps_change_card _ _ ht).trans hcard
  have hno : u (Fin.last p) = v 0 := by
    have hp := jumps_mod_two (appendNonempty v u)
    rw [hjt] at hp
    simp only [appendNonempty,append_first,append_last] at hp
    by_contra! h
    simp [Ne.symm h] at hp
  have hsub' (i) : edgeChange (appendNonempty v u) i → edgeChange (appendNonempty b a) i :=
    fun hi => hsub i ((ht i).1 hi)
  have ha (i) (hi : edgeChange u i) : edgeChange a i :=
    (right_change b a i).1 (hsub' _ ((right_change v u i).2 hi))
  have hb (i) (hi : edgeChange v i) : edgeChange b i :=
    (left_change b a i).1 (hsub' _ ((left_change v u i).2 hi))
  have hcontain := append_containment a u b v ha hb hno
  let T := univ.filter (edgeChange (appendNonempty u v))
  have hT (i) : edgeChange (appendNonempty u v) i ↔ i ∈ T := by simp [T]
  have hTcard := jumps_change_card _ T hT
  rw [jumps_append,if_neg (not_not_intro hno),Nat.add_zero] at hTcard
  rw [jumps_append] at hjt
  have hvol := (edgeComparison_iff_volume k d (appendNonempty b a) (appendNonempty v u) S ht).1 hcomp
  have hcenter := even_volume_swap k d hk a b
  have hsum : volume (q+1+(p+1)) k d (fun i => appendNonempty b a i + appendNonempty v u i) =
      volume (p+1+(q+1)) k d (fun i => appendNonempty a b i + appendNonempty u v i) := by
    simpa only [appendNonempty,append_add] using
      (even_volume_swap k d hk (fun i => b i+v i) (fun i => a i+u i))
  have hgoal : volume (p+1+q+1) k d (appendNonempty a b) ≤
      volume (p+1+q+1) k d (fun i => appendNonempty a b i + appendNonempty u v i) :=
    hcenter.le.trans (hvol.trans hsum.le)
  exact ⟨T,by split at hjt <;> omega, by omega,
    fun i hi => hcontain i ((hT i).2 hi),
    (edgeComparison_iff_volume k d (appendNonempty a b) (appendNonempty u v) T hT).2 hgoal⟩

/-- R2.H2's local witness throughout the near-defect-three region at even cutoff. -/
theorem even_near_three_witness {n : ℕ} (k d : ℕ) (y : Word (n+1))
    (hk : k%2=0) (hd : 2*d<n+1) (hj : 4≤jumps y)
    (hdef : k+2*d≤jumps y+3) : ShortWitness k d y := by
  classical
  by_cases htwo : k+2*d ≤ jumps y+2
  · exact (near_defect_two_witness k d y hd hj htwo).short
  by_cases hall : ∀ i : Fin n, y i.castSucc ≠ y i.succ
  · have hJ : jumps y=n := by simp [adjacent_sum,hall]
    exact (completely_alternating_witness k d y (by omega) hd hall).short
  push Not at hall
  obtain ⟨i,hi⟩ := hall
  have hclose : y 0 ≠ y (Fin.last n) := by
    have hp := jumps_mod_two y
    intro he
    rw [if_pos he] at hp
    omega
  obtain ⟨p,q,hp,hn⟩ : ∃ p q : ℕ, p=i.val ∧ n=p+1+q :=
    ⟨i.val,n-(i.val+1),rfl,by have := i.isLt; omega⟩
  subst n
  obtain ⟨⟨a,b⟩,rfl⟩ := (appendEquiv (p+1) (q+1)).surjective y
  have hno : ¬edgeChange (appendNonempty a b) i := fun h => h hi
  have hidx : i = splitEdge p q := Fin.ext hp.symm
  rw [hidx,split_change] at hno
  change appendNonempty a b 0 ≠ appendNonempty a b (Fin.last (p+1+q)) at hclose
  simp only [appendNonempty,append_first,append_last] at hclose
  exact even_near_three_flat k d hk a b (not_not.mp hno) hclose hd hj hdef


end RunCounts
end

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
    k < jumps y → jumps y+2 < k+2*d → (k%2=0 → jumps y+3 < k+2*d) →
    (∃ a : Fin m, y a.castSucc = y a.succ) →
    (jumps y+3 < k+2*d ∨ (∃ i j : Fin m, i.succ = j.castSucc ∧
      y i.castSucc ≠ y i.succ ∧ y j.castSucc ≠ y j.succ)) →
    (jumps y+3 < k+2*d ∨ ¬(∃ a b : Fin m, a.val+2 < b.val ∧
      y a.castSucc = y a.succ ∧ y b.castSucc = y b.succ ∧
      ∀ i : Fin m, a < i → i < b → y i.castSucc ≠ y i.succ)) →
    ∃ S : Finset (Fin m), 0 < S.card ∧ S.card ≤ 2 ∧
      (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ ∃ t : Fin (m+1) → Fin 2,
        (∀ i : Fin m, t i.castSucc ≠ t i.succ ↔ i ∈ S) ∧
          volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t i)

def H2 : Prop := ∀ (m k d : ℕ) (y : Fin (m+1) → Fin 2),
    k < m → 2 ≤ d → 2*d+1 < m+1 → 3 < jumps y → (k%2=0 → 4 < jumps y) →
    k≠m-1 → ¬(k=2 ∧ m+1=2*(d+1) ∧ hammingDist (fun _=>0) y=d+1) →
    jumps y ≤ k → k+2 < jumps y+2*d →
    (∃ a : Fin m, y a.castSucc = y a.succ) →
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
  by_cases hpos : 0 < volume (m+1) k d y
  swap
  · exact ⟨S, by omega, by omega, hy, t, ht, by omega⟩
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
  have from_short (h : RunCounts.ShortWitness k d y) :
      ∃ T : Finset (Fin m), 0 < T.card ∧ T.card ≤ 2 ∧
        (∀ i ∈ T, y i.castSucc ≠ y i.succ) ∧ ∃ t' : Fin (m+1) → Fin 2,
          (∀ i : Fin m, t' i.castSucc ≠ t' i.succ ↔ i ∈ T) ∧
            volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t' i) := by
    obtain ⟨T, hposT, hsmallT, hT, hcomp⟩ := h
    obtain ⟨t', ht'⟩ := OMA.R_mo_491521_R2.realize_edges T
    exact ⟨T, hposT, hsmallT, hT, t', ht',
      (RunCounts.edgeComparison_iff_volume k d y t' T ht').1 hcomp⟩
  by_cases hnear : k+2*d ≤ jumps y+2
  · exact from_short (RunCounts.PairWitness.short (RunCounts.near_defect_two_witness k d y (by omega) (by omega) hnear))
  by_cases halt : ∀ i : Fin m, y i.castSucc ≠ y i.succ
  · exact from_short (RunCounts.PairWitness.short (RunCounts.completely_alternating_witness k d y
      (by have := S.card_le_univ; simp at this; omega) (by omega) halt))
  by_cases heven : k%2=0 ∧ k+2*d≤jumps y+3
  · exact from_short (RunCounts.even_near_three_witness k d y heven.1 (by omega) (by omega) heven.2)
  have hflat : ∃ a : Fin m, y a.castSucc = y a.succ := by
    push Not at halt
    exact halt
  let adjacent : Prop := ∃ i j : Fin m, i.succ = j.castSucc ∧
    y i.castSucc ≠ y i.succ ∧ y j.castSucc ≠ y j.succ
  let flanked : Prop := ∃ a b : Fin m, a.val+2 < b.val ∧
    y a.castSucc = y a.succ ∧ y b.castSucc = y b.succ ∧
    ∀ i : Fin m, a < i → i < b → y i.castSucc ≠ y i.succ
  by_cases hfar : jumps y+3 < k+2*d
  swap
  · by_cases hadj : adjacent
    swap
    · have noadj (a : ℕ) : ¬ (RunCounts.changesAt y a ∧ RunCounts.changesAt y (a+1)) := by
        rintro ⟨⟨i,hi,hy⟩,j,hj,hy'⟩
        exact hadj ⟨i,j,Fin.ext (by change i.val+1=j.val; omega),hy,hy'⟩
      exact from_short (RunCounts.PairWitness.short
        (RunCounts.isolated_changes_witness k d y noadj (by omega) (by omega)))
    by_cases hflanked : flanked
    · obtain ⟨a,b,hab,ha,hb,hin⟩ := hflanked
      have hfull (q : ℕ) (hl : a.val+1 ≤ q) (hr : q ≤ b.val-1) : RunCounts.changesAt y q := by
        let i : Fin m := ⟨q,by have := b.isLt; omega⟩
        exact ⟨i,rfl,hin i (by change a.val<q; omega) (by change q<b.val; omega)⟩
      have hal : ¬ RunCounts.changesAt y (a.val+1-1) := by
        simpa only [Nat.add_sub_cancel] using (mt (RunCounts.changesAt_iff y a).1 (not_not_intro ha))
      have hbr : ¬ RunCounts.changesAt y (b.val-1+1) := by
        have heq : b.val-1+1 = b.val := by omega
        rw [heq]
        exact mt (RunCounts.changesAt_iff y b).1 (not_not_intro hb)
      exact from_short (RunCounts.PairWitness.short
        (RunCounts.witness_of_interval k d y (a:=a.val+1) (b:=b.val-1)
          (by omega) (by have := b.isLt; omega) hfull (fun _ => hal) hbr
          (Or.inl (by omega)) (Or.inr ⟨by omega,by have := b.isLt; omega,by omega⟩)))
    by_cases hc : k < jumps y
    · exact outside m k d y hkm hd hdMid hj hp htop hbalanced hc (by omega)
        (fun he => by by_contra hn; exact heven ⟨he,by omega⟩) hflat (Or.inr hadj) (Or.inr hflanked)
    · exact inside m k d y (by omega) hd hdMid hj hp htop hbalanced (by omega) (by omega) hflat
  by_cases hc : k < jumps y
  · exact outside m k d y hkm hd hdMid hj hp htop hbalanced hc (by omega)
      (fun he => hfar) hflat (Or.inl hfar) (Or.inl hfar)
  · exact inside m k d y (by omega) hd hdMid hj hp htop hbalanced (by omega) (by omega) hflat

end OMA.R_mo_491521_R2_H2_R1_H2_R1
