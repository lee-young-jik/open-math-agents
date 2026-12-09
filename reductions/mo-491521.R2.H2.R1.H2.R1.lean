import OMAReductions.R_mo_491521_R2_H2_R1
import Mathlib

/-!
A Hamming ball changes the center's transition count by at most twice
its radius. Therefore, if the center has too many transitions, the old
constrained ball is empty. If the center has sufficiently few, toggling
any two changing edges leaves the entire new ball admissible.

Exact transition accounting also settles the maximal drop and the
next-to-maximal drop when the center has a flat edge.
Only centers near the cutoff remain. The two hypotheses distinguish
whether the center itself meets the cutoff.
-/

open Finset OMA.S_mo_491521

namespace HammingLocal

open Finset OMA.S_mo_491521 OMA.R_mo_491521_R2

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
  apply card_le_card_of_injOn clamp
  · intro x hx
    obtain ⟨hxj,hxd⟩ := (mem_filter.mp hx).2
    obtain ⟨_, hside⟩ := hfull x hxj hxd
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
          rcases hside with hleft | hright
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
  · intro x hx z hz hcl
    obtain ⟨hxj,hxd⟩ := (mem_filter.mp hx).2
    obtain ⟨hzj,hzd⟩ := (mem_filter.mp hz).2
    have hdsx := clamp_distance x y p (1-y p)
    have hdsz := clamp_distance z y p (1-y p)
    change hammingDist (clamp x) (clamp y) + _ = _ at hdsx
    change hammingDist (clamp z) (clamp y) + _ = _ at hdsz
    have he : errorBit x y p = errorBit z y p := by
      rw [hcl, (hfull x hxj hxd).1] at hdsx
      rw [(hfull z hzj hzd).1] at hdsz
      omega
    funext l
    by_cases hl : l = p
    · subst l
      exact error_injective x z y p he
    · simpa [clamp, Function.update_of_ne hl] using congrFun hcl l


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


end HammingLocal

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
    k < jumps y → jumps y < k+2*d →
    ((∃ a : Fin m, y a.castSucc = y a.succ) → jumps y+1 < k+2*d) →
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
  have with_pair
      (w : ∃ i j : Fin m, i.succ = j.castSucc ∧ y i.castSucc ≠ y i.succ ∧
        y j.castSucc ≠ y j.succ ∧ ∃ t' : Fin (m+1) → Fin 2,
        (∀ l : Fin m, t' l.castSucc ≠ t' l.succ ↔ l ∈ ({i,j} : Finset (Fin m))) ∧
        jumps (fun q => y q+t' q)+2 = jumps y ∧
        volume (m+1) k d y ≤ volume (m+1) k d (fun q => y q+t' q)) :
      ∃ T : Finset (Fin m), 0 < T.card ∧ T.card ≤ 2 ∧
        (∀ i ∈ T, y i.castSucc ≠ y i.succ) ∧ ∃ t' : Fin (m+1) → Fin 2,
          (∀ i : Fin m, t' i.castSucc ≠ t' i.succ ↔ i ∈ T) ∧
            volume (m+1) k d y ≤ volume (m+1) k d (fun i => y i+t' i) := by
    obtain ⟨i,j,hij,hi,hj',t',ht',_,hle⟩ := w
    have hne : i ≠ j := by
      intro he
      subst j
      have e := congrArg Fin.val hij
      change i.val+1 = i.val at e
      omega
    refine ⟨{i,j}, by simp [hne], by simp [hne], ?_, t', ht', hle⟩
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact hi
    · exact hj'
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
  by_cases hmax : jumps y = k+2*d
  · exact with_pair (HammingLocal.saturated_pair_descent y (by omega) hmax hpos)
  by_cases hnear : k+2*d ≤ jumps y+1 ∧ ∃ a : Fin m, y a.castSucc = y a.succ
  · exact with_pair (HammingLocal.near_saturated_non_alternating_descent y hd hnear.1 hnear.2 hpos)
  by_cases hc : k < jumps y
  · exact outside m k d y hkm hd hdMid hj hp htop hbalanced hc (by omega) (fun h => by
      by_contra hn
      exact hnear ⟨by omega, h⟩)
  · exact inside m k d y (by omega) hd hdMid hj hp htop hbalanced (by omega) (by omega)

end OMA.R_mo_491521_R2_H2_R1_H2_R1
