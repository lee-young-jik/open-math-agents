import OMAReductions.R_mo_491521_R5

/- The alternating walk and upper-diagonal approach follow Ho2ru's public problem note. The edge identities are from Rainbows4Blood's R2. -/

namespace HammingR5Edges
open Finset OMA.S_mo_491521

theorem adjacent_sum {m : ℕ} (x : Fin (m+1) → Fin 2) :
    jumps x=∑ i : Fin m, if x i.castSucc≠x i.succ then 1 else 0 := by
  have eq (i : Fin m) : (∃ j : Fin (m+1), j.val=i.castSucc.val+1 ∧ x i.castSucc≠x j) ↔ x i.castSucc≠x i.succ := by
    constructor
    · rintro ⟨j,h,ne⟩; exact (Fin.ext h : j=i.succ) ▸ ne
    · intro h; exact ⟨_,rfl,h⟩
  have last : ¬ ∃ j : Fin (m+1), j.val=(Fin.last m).val+1 ∧ x (Fin.last m)≠x j := by
    rintro ⟨j,h,_⟩; have := j.isLt; simp at h; omega
  unfold jumps
  rw [card_filter,Fin.sum_univ_castSucc]
  simp only [last,if_false,add_zero]
  exact sum_congr rfl (fun i _ => if_congr (eq i) rfl rfl)

theorem realize_edges {m : ℕ} (S : Finset (Fin m)) :
    ∃ t : Fin (m+1) → Fin 2, ∀ i : Fin m, t i.castSucc≠t i.succ ↔ i∈S := by
  induction m with
  | zero => exact ⟨fun _=>0,fun i=>i.elim0⟩
  | succ m ih =>
    let T := univ.filter (fun i : Fin m => i.succ∈S)
    obtain ⟨t,ht⟩ := ih T
    let a : Fin 2 := if 0∈S then 1-t 0 else t 0
    refine ⟨Fin.cons a t,Fin.cases ?_ (fun j=>?_)⟩
    · change (a≠t 0) ↔ 0∈S
      unfold a; by_cases h : 0∈S
      · generalize t 0=c; fin_cases c <;> simp [h]
      · simp [h]
    · change (t j.castSucc≠t j.succ) ↔ j.succ∈S
      simpa [T] using ht j

theorem edge_cost {m : ℕ} (S : Finset (Fin m)) (t x : Fin (m+1) → Fin 2)
    (ht : ∀ i : Fin m, t i.castSucc≠t i.succ ↔ i∈S) :
    jumps (fun i=>x i+t i) + 2*(∑ i : Fin m, if i∈S ∧ x i.castSucc≠x i.succ then 1 else 0)
      = jumps x+S.card := by
  have count : (∑ i : Fin m, if i∈S then 1 else 0)=S.card := by simp
  rw [adjacent_sum,adjacent_sum,←count,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl; intro i _
  have E := ht i
  generalize t i.castSucc=a at E ⊢
  generalize t i.succ=b at E ⊢
  generalize x i.castSucc=c
  generalize x i.succ=e
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> by_cases i∈S <;> simp_all

theorem exchange {α : Type*} (A : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (good : (A.filter (fun x => P x ∧ ¬Q x)).card ≤ (A.filter (fun x=>¬P x ∧ Q x)).card) :
    (A.filter P).card ≤ (A.filter Q).card := by
  have L := card_filter_add_card_filter_not (s:=A.filter P) Q
  have R := card_filter_add_card_filter_not (s:=A.filter Q) P
  simp only [filter_filter] at L R
  have common : A.filter (fun x=>Q x ∧ P x)=A.filter (fun x=>P x ∧ Q x) := by ext; simp [and_comm]
  have gained : A.filter (fun x=>Q x ∧ ¬P x)=A.filter (fun x=>¬P x ∧ Q x) := by ext; simp [and_comm]
  rw [common,gained] at R
  omega


end HammingR5Edges


section
-- R2Defect
open Finset OMA.S_mo_491521 HammingR5Edges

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
-- R2Block
open Finset OMA.S_mo_491521 HammingR5Edges HammingLocal

namespace HammingBlock

def translated {m : ℕ} (t x : Fin (m+1) → Fin 2) : Fin (m+1) → Fin 2 :=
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

def bitMask {m : ℕ} (B : Finset (Fin (m+1))) (i : Fin (m+1)) : Fin 2 :=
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
-- BinaryRuns
namespace RunCounts

def positive (l : List ℕ) : Prop := ∀ a ∈ l, 0 < a

def incrementHead : List ℕ → List ℕ
  | [] => [1]
  | a :: as => (a+1) :: as

def runLengths : List Bool → List ℕ
  | [] => []
  | [_] => [1]
  | a :: b :: bs =>
      if a = b then incrementHead (runLengths (b :: bs)) else 1 :: runLengths (b :: bs)

def expand (first : Bool) : List ℕ → List Bool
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

def separate : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest => (a :: (separate rest).1, b :: (separate rest).2)

def interleave : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: _, [] => [a]
  | a :: as, b :: bs => a :: b :: interleave as bs

def compatible (a b : List ℕ) : Prop :=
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
-- CompositionCounts
open Finset

namespace RunCounts

abbrev Parts (n k : ℕ) := {c : Composition n // c.length = k}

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
noncomputable def partsEquivCuts (n k : ℕ) (hn : 0 < n) :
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
-- CountsBridge
namespace RunCounts

def WordClass (first : Bool) (p q a b : ℕ) : Type :=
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
def runsEquivParts (first : Bool) (p q a b : ℕ)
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

noncomputable def fintypeWordClass (first : Bool) (p q a b : ℕ)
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
-- ProjectRuns
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

def transitions : List Bool → ℕ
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
-- ParityRuns
open Finset OMA.S_mo_491521 HammingR5Edges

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
-- AlternatingArithmetic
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
-- PaddedComparison
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

def weight {n : ℕ} (x : Fin n → Fin 2) : ℕ := hammingDist x (fun _ => 0)

private theorem opposite_distance {n : ℕ} (x : Fin n → Fin 2) :
    weight x + hammingDist x (fun _ => 1) = n := by
  have h (b : Fin 2) : b ≠ 1 ↔ ¬ b ≠ 0 := by fin_cases b <;> decide
  simpa [weight,hammingDist,h] using
    (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i ≠ 0))

private theorem constant_jumps {m : ℕ} (c : Fin 2) :
    jumps (fun _ : Fin (m+1) => c) = 0 := by simp [adjacent_sum]

def endErrors {m : ℕ} (x : Fin (m+1) → Fin 2) : ℕ :=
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

def paddedOld (m k d : ℕ) : ℕ :=
  (univ.filter (fun x : Fin (m+1) → Fin 2 =>
    weight x ≤ d ∧ k ≤ jumps x+endErrors x)).card

def paddedNew (m k d : ℕ) : ℕ :=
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
-- LocalAlternating
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

def paddedJumps {m : ℕ} (a b : Fin 2) (x : Fin (m+1) → Fin 2) : ℕ :=
  jumps x + (if x 0 ≠ a then 1 else 0) + (if x (Fin.last m) ≠ b then 1 else 0)

def fixedVolume {m : ℕ} (a b : Fin 2) (k d : ℕ) (y : Fin (m+1) → Fin 2) : ℕ :=
  (univ.filter fun x => hammingDist x y ≤ d ∧ paddedJumps a b x ≤ k).card

def shift {m : ℕ} (y e : Fin (m+1) → Fin 2) : Fin (m+1) → Fin 2 :=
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
-- WordSplit
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

abbrev Word (n : ℕ) := Fin n → Fin 2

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

def joinThree {p q r : ℕ} (a : Word p) (b : Word q) (c : Word r) : Word (p+q+r) :=
  Fin.append (Fin.append a b) c

def joinEquiv (p q r : ℕ) : Word p × Word q × Word r ≃ Word (p+q+r) where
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
-- BlockGlobal
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

def outsideVolume {p q r : ℕ} (k d : ℕ)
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
-- GuardedReduction
open OMA.S_mo_491521 HammingR5Edges HammingLocal

namespace RunCounts

private abbrev Edges (p q r : ℕ) := (p+1)+(q+1)+r

/-- The end of a word supplies one unit of defect, and a padded
endpoint that touches an exterior flat edge supplies two. -/
def guardCost (p : ℕ) : ℕ := if p = 0 then 1 else 2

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
-- R2Witness
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

/-- The exact local gain-loss comparison appearing in the project's R2.H2. -/
def edgeComparison {m : ℕ} (k d : ℕ) (y : Word (m+1)) (S : Finset (Fin m)) : Prop :=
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
-- IsolatedEnds
open Finset OMA.S_mo_491521 HammingR5Edges HammingBlock HammingLocal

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
-- ClassifyRuns
open Finset OMA.S_mo_491521 HammingR5Edges HammingLocal

namespace RunCounts

def changesAt {n : ℕ} (y : Word (n+1)) (i : ℕ) : Prop :=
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

def PairWitness {n : ℕ} (k d : ℕ) (y : Word (n+1)) : Prop :=
  ∃ S : Finset (Fin n), S.card=2 ∧
    (∀ i ∈ S, y i.castSucc ≠ y i.succ) ∧ edgeComparison k d y S

private theorem witness_of_interval {n a b : ℕ} (k d : ℕ) (y : Word (n+1))
    (hab : a < b) (hbn : b < n) (hfull : ∀ i, a ≤ i → i ≤ b → changesAt y i)
    (hl : 0 < a → ¬ changesAt y (a-1)) (hr : ¬ changesAt y (b+1))
    (hend : 0 < a ∨ b+1 < n) (hdef : k+2*d ≤ jumps y+2) :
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
    split <;> split <;> omega
  rw [← hjoin]
  exact guarded_R2_witness k d xL xM xR hleft hright hfleft hfright halt hbound

theorem nonalternating_adjacent_witness {n : ℕ} (k d : ℕ) (y : Word (n+1))
    (hadj : ∃ a, changesAt y a ∧ changesAt y (a+1))
    (hflat : ∃ a, a < n ∧ ¬changesAt y a)
    (hdef : k+2*d ≤ jumps y+2) : PairWitness k d y := by
  obtain ⟨a,b,hab,hbn,hfull,hl,hr⟩ := maximal_interval (changesAt y) n
    (fun i ⟨j,he,_⟩ => he ▸ j.isLt) hadj
  apply witness_of_interval k d y hab hbn hfull hl hr _ hdef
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
-- AlternatingWhole
open Finset OMA.S_mo_491521 HammingR5Edges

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
-- NearDefectTwo
open Finset OMA.S_mo_491521 HammingR5Edges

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
-- EvenCut
open Finset OMA.S_mo_491521 HammingR5Edges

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

def circularJumps {n : ℕ} (x : Word (n+1)) : ℕ :=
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

def ShortWitness {n : ℕ} (k d : ℕ) (y : Word (n+1)) : Prop :=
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

/-- The cut only matters on the circular top shell, which can occur at odd cutoffs. -/
theorem cutoff_shell {n k : ℕ} (x : Word (n+1)) :
    jumps x ≤ k ↔ circularJumps x ≤ k ∨
      (circularJumps x=k+1 ∧ x 0 ≠ x (Fin.last n)) := by
  by_cases h : x 0 = x (Fin.last n)
  · simp [circularJumps,h]
  · simp [circularJumps,h]
    omega

/-- For odd cutoff the volume can change under rotation even if both path
jump counts, and hence both defects, agree. -/
theorem odd_defect_three_rotation_example :
    jumps (![0,0,0,1,0,1,0] : Word 7) = 4 ∧
    jumps (![0,0,1,0,1,0,0] : Word 7) = 4 ∧
    volume 7 3 2 (![0,0,0,1,0,1,0] : Word 7) = 16 ∧
    volume 7 3 2 (![0,0,1,0,1,0,0] : Word 7) = 18 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Erasing the extreme changes of a maximal alternating boundary block
can lose volume at defect three. Erasing a different pair can still gain. -/
theorem odd_boundary_block_example :
    jumps (![0,1,0,1,1,0,0,0,0] : Word 9) = 4 ∧
    volume 9 1 3 (![0,1,0,1,1,0,0,0,0] : Word 9) = 5 ∧
    volume 9 1 3 (![0,0,1,1,1,0,0,0,0] : Word 9) = 4 ∧
    volume 9 1 3 (![0,0,1,0,0,0,0,0,0] : Word 9) = 7 := by
  decide

/-- Pair negative positions with positive positions at offset D+1.
This is the counting step for the diameter bound on the cycle of one-jump words. -/
theorem diameter_lift_bound (D : ℕ) (s : Finset ℤ)
    (h : ∀ x ∈ s, -(D : ℤ) ≤ x ∧ x ≤ D)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, x-y ≠ (D : ℤ)+1) :
    s.card ≤ D+1 := by
  let f (x : ℤ) := if x < 0 then x+(D : ℤ)+1 else x
  have himg : ∀ x ∈ s, f x ∈ Icc (0 : ℤ) (D : ℤ) := by
    intro x hx
    obtain ⟨hl,hr⟩ := h x hx
    rw [mem_Icc]
    dsimp [f]
    split <;> omega
  have hinj : Set.InjOn f (↑s : Set ℤ) := by
    intro x hx y hy hxy
    dsimp [f] at hxy
    split at hxy <;> split at hxy
    · omega
    · exact False.elim (hgap y hy x hx (by omega))
    · exact False.elim (hgap x hx y hy (by omega))
    · omega
  have hc := card_le_card_of_injOn f himg hinj
  simpa [Int.card_Icc] using hc


end RunCounts
end


section
-- CircleOne
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

private def circleDistance (n : ℕ) (x y : ℤ) : ℤ :=
  min |x-y| (2*(n : ℤ)-|x-y|)

/-- The anticode bound on an integral cycle of circumference twice its antipodal distance. -/
theorem circle_diameter_bound (n D : ℕ) (s : Finset ℤ) (hDn : D < n)
    (hrange : ∀ x ∈ s, 0≤x ∧ x < 2*(n : ℤ))
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, circleDistance n x y≤D) :
    s.card≤D+1 := by
  by_cases he : s.Nonempty
  · obtain ⟨u,hu⟩ := he
    have ⟨hu0,hu1⟩ := hrange u hu
    let f (x : ℤ) := if x-u>n then x-u-2*(n : ℤ)
      else if x-u< -(n : ℤ) then x-u+2*(n : ℤ) else x-u
    have hb (x : ℤ) (hx : x∈s) : -(D : ℤ)≤f x ∧ f x≤D := by
      have ⟨hx0,hx1⟩ := hrange x hx
      have h := hdiam x hx u hu
      unfold circleDistance at h
      dsimp [f]
      by_cases hi : 0≤x-u
      · rw [abs_of_nonneg hi] at h
        split_ifs <;> omega
      · rw [abs_of_neg (by omega : x-u < 0)] at h
        split_ifs <;> omega
    have hf : Set.InjOn f (↑s : Set ℤ) := by
      intro x hx y hy eq
      have ⟨hx0,hx1⟩ := hrange x hx
      have ⟨hy0,hy1⟩ := hrange y hy
      dsimp [f] at eq
      split_ifs at eq <;> omega
    have hg (x : ℤ) (hx : x∈s) (y : ℤ) (hy : y∈s) :
        f x-f y≠(D : ℤ)+1 := by
      intro eq
      have ⟨hx0,hx1⟩ := hrange x hx
      have ⟨hy0,hy1⟩ := hrange y hy
      have h := hdiam x hx y hy
      unfold circleDistance at h
      dsimp [f] at eq
      by_cases hi : 0≤x-y
      · rw [abs_of_nonneg hi] at h
        split_ifs at eq <;> omega
      · rw [abs_of_neg (by omega : x-y < 0)] at h
        split_ifs at eq <;> omega
    rw [← card_image_of_injOn hf]
    apply diameter_lift_bound
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact hb v hv
    · intro x hx y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact hg v hv w hw
  · simp [not_nonempty_iff_eq_empty.mp he]

private def stepWord (n : ℕ) (b : Fin 2) (a : ℕ) : Word n :=
  fun i => if i.val < a then b else b+1

private theorem bit_other (b c : Fin 2) (h : b≠c) : c=b+1 := by
  fin_cases b <;> fin_cases c <;> first | decide | exact (h rfl).elim

private theorem bit_step_ne (b : Fin 2) : b≠b+1 := by
  fin_cases b <;> decide

private theorem step_diff_iff {n a c : ℕ} (b : Fin 2) (i : Fin n) :
    stepWord n b a i ≠ stepWord n b c i ↔ min a c ≤ i.val ∧ i.val < max a c := by
  unfold stepWord
  split_ifs <;> simp [Ne.symm (bit_step_ne b)] <;> omega

private theorem step_distance_same {n a c : ℕ} (ha : a≤n) (hc : c≤n) (b : Fin 2) :
    hammingDist (stepWord n b a) (stepWord n b c) = max a c-min a c := by
  unfold hammingDist
  rw [← card_map Fin.valEmbedding]
  have he : (univ.filter (fun i : Fin n => stepWord n b a i ≠ stepWord n b c i)).map
      Fin.valEmbedding = Ico (min a c) (max a c) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact mem_Ico.mpr ((step_diff_iff b i).1 (mem_filter.mp hi).2)
    · intro hj
      obtain ⟨hl,hr⟩ := mem_Ico.mp hj
      let i : Fin n := ⟨j,by omega⟩
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(step_diff_iff b i).2 ⟨hl,hr⟩⟩,rfl⟩
  rw [he,Nat.card_Ico]

private theorem stepBit_succ (b : Fin 2) : b+1+1=b := by
  fin_cases b <;> decide

private theorem step_complement {n c : ℕ} (b : Fin 2) (i : Fin n) :
    stepWord n (b+1) c i = stepWord n b c i+1 := by
  unfold stepWord
  split <;> rfl

private theorem step_distance_opp {n a c : ℕ} (ha : a≤n) (hc : c≤n) (b : Fin 2) :
    hammingDist (stepWord n b a) (stepWord n (b+1) c) = n-(max a c-min a c) := by
  have he (i : Fin n) :
      stepWord n b a i ≠ stepWord n (b+1) c i ↔
        ¬(stepWord n b a i ≠ stepWord n b c i) := by
    rw [step_complement]
    generalize stepWord n b a i=x
    generalize stepWord n b c i=y
    fin_cases x <;> fin_cases y <;> decide
  have hsum := card_filter_add_card_filter_not
    (s:=univ) (fun i : Fin n => stepWord n b a i ≠ stepWord n b c i)
  have heq : (univ.filter (fun i : Fin n => ¬stepWord n b a i ≠ stepWord n b c i)) =
      univ.filter (fun i : Fin n => stepWord n b a i ≠ stepWord n (b+1) c i) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,he i]
  rw [heq,card_univ,Fintype.card_fin] at hsum
  change hammingDist (stepWord n b a) (stepWord n b c) +
    hammingDist (stepWord n b a) (stepWord n (b+1) c) = n at hsum
  rw [step_distance_same ha hc] at hsum
  omega



private def changeSet {m : ℕ} (w : Word (m+1)) : Finset (Fin m) :=
  univ.filter fun i => w i.castSucc ≠ w i.succ

private theorem changeSet_card {m : ℕ} (w : Word (m+1)) :
    (changeSet w).card=jumps w := by
  rw [adjacent_sum]
  exact card_filter _ _

private theorem step_changes {m a : ℕ} (b : Fin 2) (i : Fin m) :
    stepWord (m+1) b a i.castSucc ≠ stepWord (m+1) b a i.succ ↔ i.val+1=a := by
  unfold stepWord
  simp only [Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> simp <;> omega

private theorem step_le_one {m a : ℕ} (b : Fin 2) : jumps (stepWord (m+1) b a) ≤ 1 := by
  rw [← changeSet_card, card_le_one]
  intro i hi j hj
  have he : i.val+1=a := (step_changes b i).1 (mem_filter.mp hi).2
  have hf : j.val+1=a := (step_changes b j).1 (mem_filter.mp hj).2
  exact Fin.ext (by omega)

private theorem word_eq_of_same_edges {m : ℕ} (w z : Word (m+1)) (h₀ : w 0=z 0)
    (h : ∀ i : Fin m, w i.castSucc ≠ w i.succ ↔ z i.castSucc ≠ z i.succ) :
    w=z := by
  have all (j : ℕ) (hj : j < m+1) : w ⟨j,hj⟩=z ⟨j,hj⟩ := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      let e : Fin m := ⟨j,by omega⟩
      have hp : w e.castSucc=z e.castSucc := ih (by omega)
      change w e.succ=z e.succ
      by_cases hw : w e.castSucc=w e.succ
      · have hz : z e.castSucc=z e.succ := by
          by_contra hz
          exact ((h e).2 hz) hw
        exact hw.symm.trans (hp.trans hz)
      · rw [bit_other _ _ hw,bit_other _ _ ((h e).1 hw),hp]
  funext i
  exact all i.val i.isLt

private theorem all_as_step {m : ℕ} (w : Word (m+1)) (hw : jumps w≤1) :
    ∃ b : Fin 2, ∃ a : ℕ, a < m+1 ∧ w=stepWord (m+1) b a := by
  by_cases he : (changeSet w).Nonempty
  · obtain ⟨i,hi⟩ := he
    refine ⟨w 0,i.val+1,by have := i.isLt; omega,?_⟩
    apply word_eq_of_same_edges
    · simp [stepWord]
    · intro j
      rw [step_changes]
      constructor
      · intro hj
        have hj' : j ∈ changeSet w := mem_filter.mpr ⟨mem_univ _,hj⟩
        have hcard : (changeSet w).card≤1 := (changeSet_card w).symm ▸ hw
        have eq := card_le_one.mp hcard j hj' i hi
        simp [eq]
      · intro hj
        have eq : j=i := Fin.ext (by omega)
        subst j
        exact (mem_filter.mp hi).2
  · refine ⟨w 0+1,0,by omega,?_⟩
    apply word_eq_of_same_edges
    · have h : ∀ b : Fin 2, b+1+1=b := by intro b; fin_cases b <;> decide
      simpa [stepWord] using (h (w 0)).symm
    · intro i
      rw [step_changes]
      have hg : w i.castSucc=w i.succ := by
        by_contra hc
        exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
      simp [hg]


private theorem circle_comm (n : ℕ) (a c : ℤ) :
    circleDistance n a c = circleDistance n c a := by simp [circleDistance,abs_sub_comm]

private theorem circle_offset (n : ℕ) (a c t : ℤ) :
    circleDistance n (t+a) (t+c) = circleDistance n a c := by
  unfold circleDistance
  rw [show t+a-(t+c)=a-c by omega]

private theorem circle_same {n a c : ℕ} (ha : a≤n) (hc : c≤n) :
    circleDistance n (a : ℤ) (c : ℤ) = ↑(max a c-min a c) := by
  have he : |(a : ℤ)-(c : ℤ)| = (↑(max a c-min a c) : ℤ) := by
    rcases le_total a c with h | h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (by omega : (a : ℤ)-c≤0)]
      omega
    · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (by omega : 0≤(a : ℤ)-c)]
      omega
  rw [circleDistance,he]
  exact min_eq_left (by omega)

private theorem circle_cross {n a c : ℕ} (ha : a≤n) (hc : c≤n) :
    circleDistance n (a : ℤ) ((n : ℤ)+c) = ↑(n-(max a c-min a c)) := by
  rw [circleDistance,abs_of_nonpos (by omega : (a : ℤ)-((n : ℤ)+c)≤0)]
  rcases le_total a c with h | h
  · rw [max_eq_right h,min_eq_left h,min_eq_right (by omega)]
    omega
  · rw [max_eq_left h,min_eq_right h,min_eq_left (by omega)]
    omega

private def circleWord (n t : ℕ) : Word n :=
  if t < n then stepWord n 1 t else stepWord n 0 (t-n)

private theorem circleWord_dist {n t u : ℕ} (ht : t < 2*n) (hu : u < 2*n) :
    (hammingDist (circleWord n t) (circleWord n u) : ℤ) = circleDistance n t u := by
  by_cases h₁ : t < n
  · by_cases h₂ : u < n
    · simp only [circleWord,h₁,h₂,if_true]
      rw [step_distance_same (by omega : t≤n) (by omega : u≤n)]
      exact (circle_same (by omega) (by omega)).symm
    · simp only [circleWord,h₁,h₂,if_true,if_false]
      have hd := step_distance_opp (b:=1) (by omega : t≤n) (by omega : u-n≤n)
      change hammingDist (stepWord n 1 t) (stepWord n 0 (u-n)) = _ at hd
      rw [hd,← circle_cross (by omega : t≤n) (by omega : u-n≤n)]
      congr 1
      omega
  · by_cases h₂ : u < n
    · simp only [circleWord,h₁,h₂,if_true,if_false]
      rw [hammingDist_comm,circle_comm]
      have hd := step_distance_opp (b:=1) (by omega : u≤n) (by omega : t-n≤n)
      change hammingDist (stepWord n 1 u) (stepWord n 0 (t-n)) = _ at hd
      rw [hd,← circle_cross (by omega : u≤n) (by omega : t-n≤n)]
      congr 1
      omega
    · simp only [circleWord,h₁,h₂,if_false]
      rw [step_distance_same (by omega : t-n≤n) (by omega : u-n≤n),
        ← circle_same (by omega : t-n≤n) (by omega : u-n≤n)]
      have ht' : (t : ℤ)=(n : ℤ)+(↑(t-n) : ℤ) := by omega
      have hu' : (u : ℤ)=(n : ℤ)+(↑(u-n) : ℤ) := by omega
      conv_rhs => rw [ht',hu']
      exact (circle_offset n (↑(t-n)) (↑(u-n)) n).symm

private theorem circleWord_le_one {m : ℕ} (t : ℕ) : jumps (circleWord (m+1) t) ≤ 1 := by
  unfold circleWord
  split <;> exact step_le_one _

private theorem circleWord_surj {m : ℕ} (w : Word (m+1)) (hw : jumps w≤1) :
    ∃ t < 2*(m+1), circleWord (m+1) t=w := by
  obtain ⟨b,a,ha,rfl⟩ := all_as_step w hw
  fin_cases b
  · exact ⟨m+1+a,by omega,by simp [circleWord,show ¬(m+1+a < m+1) by omega]⟩
  · exact ⟨a,by omega,by simp [circleWord,ha]⟩

private def ballOnCircle (n d : ℕ) (y : Word n) : Finset ℕ :=
  (range (2*n)).filter fun t => hammingDist (circleWord n t) y≤d

private theorem circleWord_inj {n t u : ℕ} (ht : t < 2*n) (hu : u < 2*n)
    (he : circleWord n t = circleWord n u) : t=u := by
  have hd := circleWord_dist ht hu
  rw [he,hammingDist_self,Nat.cast_zero,circleDistance] at hd
  by_cases h : (0 : ℤ)≤(t : ℤ)-u
  · rw [abs_of_nonneg h] at hd
    omega
  · rw [abs_of_neg (by omega : (t : ℤ)-u < 0)] at hd
    omega

private theorem one_volume_eq_circle {m : ℕ} (d : ℕ) (y : Word (m+1)) :
    volume (m+1) 1 d y = (ballOnCircle (m+1) d y).card := by
  classical
  let T := ballOnCircle (m+1) d y
  have hi : Set.InjOn (circleWord (m+1)) (↑T : Set ℕ) := by
    intro t ht u hu he
    exact circleWord_inj (mem_range.mp (mem_filter.mp ht).1)
      (mem_range.mp (mem_filter.mp hu).1) he
  have himage : T.image (circleWord (m+1)) =
      univ.filter (fun w : Word (m+1) => jumps w≤1 ∧ hammingDist w y≤d) := by
    ext w
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨circleWord_le_one t,(mem_filter.mp ht).2⟩
    · rintro ⟨hJ,hD⟩
      obtain ⟨t,ht,rfl⟩ := circleWord_surj w hJ
      exact ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,hD⟩,rfl⟩
  unfold volume
  rw [←himage,card_image_of_injOn hi]

private theorem one_volume_upper {m d : ℕ} (hd : 2*d < m+1) (y : Word (m+1)) :
    volume (m+1) 1 d y≤2*d+1 := by
  rw [one_volume_eq_circle]
  let T := ballOnCircle (m+1) d y
  let f : ℕ ↪ ℤ := ⟨Int.ofNat,by intro a b h; exact Int.ofNat.inj h⟩
  have hc : (T.map f).card≤2*d+1 := by
    apply circle_diameter_bound (m+1) (2*d) (T.map f) hd
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ht
      have hr := mem_range.mp (mem_filter.mp hi).1
      change 0≤(i : ℤ) ∧ (i : ℤ) < 2*(m+1 : ℕ)
      omega
    · intro t ht u hu
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ht
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hu
      obtain ⟨hiR,hiD⟩ := mem_filter.mp hi
      obtain ⟨hjR,hjD⟩ := mem_filter.mp hj
      change circleDistance (m+1) (i : ℤ) (j : ℤ)≤(2*d : ℕ)
      rw [← circleWord_dist (mem_range.mp hiR) (mem_range.mp hjR)]
      have h := hammingDist_triangle_right (circleWord (m+1) i) (circleWord (m+1) j) y
      omega
  simpa only [card_map] using hc

private theorem circleWord_const {n : ℕ} :
    circleWord n n = fun _ => 1 := by
  funext i
  simp [circleWord,stepWord]

private theorem one_volume_lower {m d : ℕ} (hd : 2*d < m+1) :
    2*d+1≤volume (m+1) 1 d (fun _=>1) := by
  rw [one_volume_eq_circle]
  let n := m+1
  have hsubset : Icc (n-d) (n+d) ⊆ ballOnCircle n d (fun _=>1) := by
    intro t ht
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp ht
    have hn : 0 < n := by dsimp [n]; omega
    have hd' : 2*d < n := hd
    have htr : t < 2*n := by omega
    have hnr : n < 2*n := by omega
    apply mem_filter.mpr
    refine ⟨mem_range.mpr htr,?_⟩
    have he := circleWord_dist htr hnr
    rw [circleWord_const] at he
    have hb : |(t : ℤ)-(n : ℤ)|≤d := abs_le.mpr (by omega)
    unfold circleDistance at he
    have hmin := min_le_left |(t : ℤ)-(n : ℤ)| (2*(n : ℤ)-|(t : ℤ)-(n : ℤ)|)
    omega
  have hcard := card_le_card hsubset
  rw [Nat.card_Icc] at hcard
  have hd' : 2*d < n := hd
  have he : n+d+1-(n-d)=2*d+1 := by omega
  exact he ▸ hcard

/-- The original Hamming-ball volume inequality at jump cutoff one. -/
theorem volume_cutoff_one (n d : ℕ) (y : Word n) (hd : 2*d < n) :
    volume n 1 d y ≤ volume n 1 d (fun _ => 1) := by
  cases n with
  | zero => omega
  | succ m => exact (one_volume_upper hd y).trans (one_volume_lower hd)

theorem volume_cutoff_one_constant (n d : ℕ) (hd : 2*d < n) :
    volume n 1 d (fun _ => 1) = 2*d+1 := by
  cases n with
  | zero => omega
  | succ m => exact le_antisymm (one_volume_upper hd _) (one_volume_lower hd)


end RunCounts
end


section
-- AlternatingDual
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

/-- Alternate the bit added at consecutive coordinates. -/
def alternatingToggle {n : ℕ} (x : Word n) : Word n :=
  fun i => x i + ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

theorem alternatingToggle_dist {n : ℕ} (x y : Word n) :
    hammingDist (alternatingToggle x) (alternatingToggle y) = hammingDist x y := by
  unfold alternatingToggle
  exact hammingDist_comp (x:=x) (y:=y)
    (fun (i : Fin n) (b : Fin 2) => b + (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun _ _ _ h => add_right_cancel h)

private theorem add_bit_twice (a b : Fin 2) : (a+b)+b=a := by
  fin_cases a <;> fin_cases b <;> decide

def alternatingToggleEquiv (n : ℕ) : Word n ≃ Word n where
  toFun := alternatingToggle
  invFun := alternatingToggle
  left_inv w := by funext i; exact add_bit_twice _ _
  right_inv w := by funext i; exact add_bit_twice _ _

private theorem edge_flip (a b c e : Fin 2) (h : c≠e) :
    (a+c ≠ b+e) ↔ a=b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    first | decide | exact (h rfl).elim

theorem alternatingToggle_jumps {m : ℕ} (x : Word (m+1)) :
    jumps x+jumps (alternatingToggle x)=m := by
  rw [adjacent_sum,adjacent_sum,←sum_add_distrib]
  have he (i : Fin m) :
      alternatingToggle x i.castSucc ≠ alternatingToggle x i.succ ↔
        x i.castSucc=x i.succ := by
    apply edge_flip
    intro h
    have hv := congrArg Fin.val h
    change i.val%2=(i.val+1)%2 at hv
    omega
  have e (i : Fin m) :
      (if x i.castSucc ≠ x i.succ then (1 : ℕ) else 0)+
      (if alternatingToggle x i.castSucc ≠ alternatingToggle x i.succ then 1 else 0)=1 := by
    rw [if_congr (he i) rfl rfl]
    by_cases h : x i.castSucc=x i.succ <;> simp [h]
  calc
    _ = ∑ _ : Fin m, (1 : ℕ) := sum_congr rfl (fun i _ => e i)
    _ = m := by simp

private theorem ball_of_equiv {m d : ℕ} (y : Word (m+1)) :
    (univ.filter (fun w : Word (m+1) => hammingDist w y≤d)).card =
      (univ.filter (fun w : Word (m+1) => hammingDist w (fun _=>1)≤d)).card := by
  let F : Word (m+1) ≃ Word (m+1) :=
    ⟨fun w i => w i+(y i+1),fun w i => w i+(y i+1),
      by intro w; funext i; exact add_bit_twice _ _,
      by intro w; funext i; exact add_bit_twice _ _⟩
  have hb (b : Fin 2) : b+(b+1)=1 := by fin_cases b <;> decide
  have hF : F y = (fun _=>1) := by funext i; exact hb _
  have hd (w : Word (m+1)) : hammingDist (F w) (F y)=hammingDist w y :=
    hammingDist_comp (fun i b => b+(y i+1)) (fun _ _ _ h => add_right_cancel h)
  apply card_equiv F
  intro w
  simp only [mem_filter,mem_univ,true_and,←hF,hd]

theorem alternatingToggle_volume_partition {m k d : ℕ} (hk : k < m) (y : Word (m+1)) :
    volume (m+1) k d y + volume (m+1) (m-1-k) d (alternatingToggle y) =
      (univ.filter (fun w : Word (m+1) => hammingDist w y≤d)).card := by
  let B := univ.filter (fun w : Word (m+1) => hammingDist w y≤d)
  have hlow : B.filter (fun w => jumps w≤k) =
      univ.filter (fun w => jumps w≤k ∧ hammingDist w y≤d) := by
    ext w
    simp [B,and_comm]
  have hhigh : (B.filter (fun w => ¬jumps w≤k)).card =
      volume (m+1) (m-1-k) d (alternatingToggle y) := by
    unfold volume
    apply card_equiv (alternatingToggleEquiv (m+1))
    intro w
    change _ ↔ alternatingToggle w ∈ _
    simp only [B,mem_filter,mem_univ,true_and,alternatingToggle_dist]
    have hJ := alternatingToggle_jumps w
    omega
  unfold volume at hhigh ⊢
  rw [←hlow,←hhigh]
  exact card_filter_add_card_filter_not (s:=B) _

/-- Maximizing the volume at one cutoff is equivalent to minimizing it
at the complementary cutoff around the alternating center. -/
theorem alternatingToggle_volume_dual {m k d : ℕ} (hk : k < m) (y : Word (m+1)) :
    volume (m+1) k d y ≤ volume (m+1) k d (fun _=>1) ↔
      volume (m+1) (m-1-k) d (alternatingToggle (fun _=>1)) ≤
        volume (m+1) (m-1-k) d (alternatingToggle y) := by
  have hy := alternatingToggle_volume_partition hk (d:=d) y
  rw [ball_of_equiv y] at hy
  have hc := alternatingToggle_volume_partition hk (d:=d) (fun _=>1)
  omega

theorem cutoff_length_sub_three_iff (n d : ℕ) (y : Word (n+3)) :
    volume (n+3) n d y ≤ volume (n+3) n d (fun _=>1) ↔
      volume (n+3) 1 d (alternatingToggle (fun _=>1)) ≤
        volume (n+3) 1 d (alternatingToggle y) := by
  have he : (n+2)-1-n=1 := by omega
  simpa only [he] using
    (alternatingToggle_volume_dual (m:=n+2) (k:=n) (d:=d) (by omega) y)


end RunCounts
end


section
-- AlternatingCounts
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

/-- Product of the two counts of positive compositions of the color classes. -/
def balancedRuns (n t w : ℕ) : ℕ :=
  (w-1).choose t * (n-w-1).choose t

theorem distances_add {n : ℕ} (x : Word n) :
    hammingDist x (fun _ => 0) + hammingDist x (fun _ => 1) = n := by
  unfold hammingDist
  simp only [card_filter, ← sum_add_distrib]
  trans ∑ _ : Fin n, 1
  · apply sum_congr rfl
    intro i _
    generalize x i = z
    fin_cases z <;> decide
  · simp

/-- Count words of weight w with fixed starting bit and given total number of runs. -/
theorem fixed_weight_runs (m w a b : ℕ) (hw : 0 < w) (hnw : w < m+1)
    (ha : 0 < a) (hb : 0 < b) (hab : a = b ∨ a = b+1) (s : Fin 2) :
    (univ.filter fun x : Word (m+1) =>
      x 0 = s ∧ hammingDist x (fun _ => 0) = w ∧ jumps x + 1 = a+b).card =
      if s = 0 then (m+1-w-1).choose (a-1) * (w-1).choose (b-1)
      else (w-1).choose (a-1) * (m+1-w-1).choose (b-1) := by
  classical
  fin_cases s
  · simpa using card_project_run_class m (m+1-w) w a b 0 (by omega)
      (by omega) hw ha hb hab
  · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, if_false]
    convert card_project_run_class m w (m+1-w) a b 1
      (by omega) hw (by omega) ha hb hab using 2
    ext x
    simp only [mem_filter, mem_univ, true_and]
    have he := distances_add x
    rw [show hammingDist x (fun _ => (0 : Fin 2)) = w ↔
      hammingDist x (fun _ => (1 : Fin 2)) = m+1-w by omega]

def weightJumpClass (m w j : ℕ) : Finset (Word (m+1)) :=
  univ.filter fun x => hammingDist x (fun _ => 0) = w ∧ jumps x + 1 = j+1

private theorem weightJumpClass_split (m w j : ℕ) :
    (weightJumpClass m w j).card =
      (univ.filter fun x : Word (m+1) =>
        x 0 = 0 ∧ hammingDist x (fun _ => 0) = w ∧ jumps x + 1 = j+1).card +
      (univ.filter fun x : Word (m+1) =>
        x 0 = 1 ∧ hammingDist x (fun _ => 0) = w ∧ jumps x + 1 = j+1).card := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [weightJumpClass, mem_union, mem_filter, mem_univ, true_and, ← or_and_right]
    have hz : x 0 = 0 ∨ x 0 = 1 := by
      generalize x 0 = z
      fin_cases z <;> simp
    simp [hz]
  · apply disjoint_left.mpr
    intro x h0 h1
    simp only [mem_filter, mem_univ, true_and] at h0 h1
    exact (zero_ne_one : (0 : Fin 2) ≠ 1) (h0.1.symm.trans h1.1)

theorem weightJumpClass_odd (m w t : ℕ) (hw : 0 < w) (hnw : w < m+1) :
    (weightJumpClass m w (2*t+1)).card = 2 * balancedRuns (m+1) t w := by
  classical
  rw [weightJumpClass_split]
  have e : 2*t+1+1 = (t+1)+(t+1) := by omega
  rw [e, fixed_weight_runs m w (t+1) (t+1) hw hnw (by omega) (by omega) (Or.inl rfl),
    fixed_weight_runs m w (t+1) (t+1) hw hnw (by omega) (by omega) (Or.inl rfl)]
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, add_tsub_cancel_right, balancedRuns]
  ring

theorem weightJumpClass_even (m w t : ℕ) (hw : 0 < w) (hnw : w < m+1) :
    (weightJumpClass m w (2*t+2)).card =
      (m+1-w-1).choose (t+1) * (w-1).choose t +
        (w-1).choose (t+1) * (m+1-w-1).choose t := by
  classical
  rw [weightJumpClass_split]
  have e : 2*t+2+1 = (t+1+1)+(t+1) := by omega
  rw [e, fixed_weight_runs m w (t+1+1) (t+1) hw hnw (by omega) (by omega) (Or.inr rfl),
    fixed_weight_runs m w (t+1+1) (t+1) hw hnw (by omega) (by omega) (Or.inr rfl)]
  simp

/-- Adjacent odd and even levels have the same weight profile up to a scalar. -/
theorem weightJumpClass_even_scaled (m w t : ℕ) (hw : 0 < w) (hnw : w < m+1) :
    (t+1) * (weightJumpClass m w (2*t+2)).card =
      (m+1-(2*t+2)) * balancedRuns (m+1) t w := by
  rw [weightJumpClass_even m w t hw hnw, balancedRuns]
  simp only [Nat.mul_add]
  have hc (A B : ℕ) : (t+1)*(A.choose (t+1)*B.choose t) =
      (A-t)*(A.choose t * B.choose t) := by
    calc
      _ = (A.choose (t+1)*(t+1))*B.choose t := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq]; ring
  rw [hc, hc]
  by_cases h1 : t ≤ w-1
  · by_cases h2 : t ≤ m+1-w-1
    · rw [mul_comm ((m+1-w-1).choose t) ((w-1).choose t), ← add_mul]
      congr 1
      omega
    · have h := Nat.choose_eq_zero_of_lt (show m+1-w-1 < t by omega)
      simp [h]
  · have h := Nat.choose_eq_zero_of_lt (show w-1 < t by omega)
    simp [h]


end RunCounts
end


section
-- AlternatingTilt
open Finset

namespace RunCounts

/-- Compare the masses of a lower set after normalizing. The cross-product
form allows points outside the support of either mass. -/
theorem sum_cross_le {α : Type*} [DecidableEq α]
    (s u : Finset α) (hs : s ⊆ u) (p q : α → ℕ)
    (h : ∀ a ∈ s, ∀ b ∈ u \ s, q a * p b ≤ p a * q b) :
    (∑ a ∈ s, q a) * (∑ b ∈ u, p b) ≤
      (∑ a ∈ s, p a) * (∑ b ∈ u, q b) := by
  have hcross : (∑ a ∈ s, q a) * (∑ b ∈ u \ s, p b) ≤
      (∑ a ∈ s, p a) * (∑ b ∈ u \ s, q b) := by
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro a ha
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun b hb => h a ha b hb
  rw [← sum_sdiff hs (f := p), ← sum_sdiff hs (f := q)]
  simpa only [mul_add, mul_comm (∑ a ∈ s, q a) (∑ a ∈ s, p a)] using
    Nat.add_le_add_right hcross ((∑ a ∈ s, p a) * (∑ a ∈ s, q a))

/-- An integer form of the likelihood ratio for increasing the balanced run count. -/
theorem balancedRuns_succ_mul (n t w : ℕ) :
    (t+1)^2 * balancedRuns n (t+1) w =
      ((w-1)-t)*((n-w-1)-t) * balancedRuns n t w := by
  unfold balancedRuns
  calc
    (t+1)^2 * ((w-1).choose (t+1) * (n-w-1).choose (t+1)) =
        ((w-1).choose (t+1) * (t+1)) * ((n-w-1).choose (t+1) * (t+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]; ring

private theorem symmetric_tilt (n t a b : ℕ) (hab : a ≤ b) (habn : a+b ≤ n) :
    ((a-1)-t)*((n-a-1)-t) ≤ ((b-1)-t)*((n-b-1)-t) := by
  by_cases ha : a ≤ t+1
  · have hz : a-1-t = 0 := by omega
    simp [hz]
  · let A := a-1-t
    let B := n-b-1-t
    let D := b-a
    have hAB : A ≤ B := by dsimp [A,B]; omega
    have h1 : n-a-1-t = B+D := by dsimp [B,D]; omega
    have h2 : b-1-t = A+D := by dsimp [A,D]; omega
    change A*(n-a-1-t) ≤ (b-1-t)*B
    rw [h1,h2, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add_left (by simpa [mul_comm] using Nat.mul_le_mul_right D hAB) _

theorem balancedRuns_cross_le (n t a b : ℕ) (hab : a ≤ b) (habn : a+b ≤ n) :
    balancedRuns n (t+1) a * balancedRuns n t b ≤
      balancedRuns n t a * balancedRuns n (t+1) b := by
  apply Nat.le_of_mul_le_mul_left (c := (t+1)^2) _ (by positivity)
  calc
    (t+1)^2 * (balancedRuns n (t+1) a * balancedRuns n t b) =
        (((a-1)-t)*((n-a-1)-t)) * (balancedRuns n t a * balancedRuns n t b) := by
      rw [← mul_assoc, balancedRuns_succ_mul, mul_assoc]
    _ ≤ (((b-1)-t)*((n-b-1)-t)) * (balancedRuns n t a * balancedRuns n t b) :=
      Nat.mul_le_mul_right _ (symmetric_tilt n t a b hab habn)
    _ = (t+1)^2 * (balancedRuns n t a * balancedRuns n (t+1) b) := by
      calc
        _ = (((b-1)-t)*((n-b-1)-t) * balancedRuns n t b) * balancedRuns n t a := by ring
        _ = _ := by rw [← balancedRuns_succ_mul]; ring


end RunCounts
end


section
-- AlternatingMass
open Finset

namespace RunCounts

def lowRunMass (n d t : ℕ) : ℕ := ∑ w ∈ Icc 1 d, balancedRuns n t w

def totalRunMass (n t : ℕ) : ℕ := ∑ w ∈ Icc 1 (n-1), balancedRuns n t w

private theorem balancedRuns_reverse {n w : ℕ} (t : ℕ) (hw : w ≤ n) :
    balancedRuns n t (n-w) = balancedRuns n t w := by
  unfold balancedRuns
  rw [show n-(n-w)=w by omega, mul_comm]

private theorem lowRunMass_symmetric (n d t : ℕ) (hn : 2*d<n) :
    ∑ w ∈ Icc (n-d) (n-1), balancedRuns n t w = lowRunMass n d t := by
  unfold lowRunMass
  apply sum_bij (fun (w : ℕ) _ => n-w)
  · intro w hw
    simp only [mem_Icc] at hw ⊢
    omega
  · intro a ha b hb he
    simp only [mem_Icc] at ha hb
    omega
  · intro a ha
    simp only [mem_Icc] at ha
    refine ⟨n-a, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro a ha
    simp only [mem_Icc] at ha
    exact (balancedRuns_reverse t (by omega)).symm

/-- The proportion of words of low weight decreases with the balanced run count. -/
theorem lowRunMass_succ (n d t : ℕ) (hn : 2*d<n) :
    lowRunMass n d (t+1) * totalRunMass n t ≤ lowRunMass n d t * totalRunMass n (t+1) := by
  let u := Icc (1 : ℕ) (n-1)
  let s := Icc (1 : ℕ) d
  let v := Icc (n-d) (n-1)
  have hv : v ⊆ u := by
    intro a ha
    simp only [v,u,mem_Icc] at ha ⊢
    omega
  have hs : s ⊆ u \ v := by
    intro a ha
    simp only [s,u,v,mem_Icc,mem_sdiff] at ha ⊢
    omega
  have hc := sum_cross_le s (u \ v) hs (balancedRuns n t) (balancedRuns n (t+1)) (by
    intro a ha b hb
    simp only [s,u,v,mem_Icc,mem_sdiff] at ha hb
    exact balancedRuns_cross_le n t a b (by omega) (by omega))
  have hdecomp (r : ℕ) : totalRunMass n r =
      (∑ w ∈ u \ v, balancedRuns n r w) + lowRunMass n d r := by
    rw [← lowRunMass_symmetric n d r hn]
    exact (sum_sdiff hv).symm
  rw [hdecomp t,hdecomp (t+1),mul_add,mul_add]
  rw [mul_comm (lowRunMass n d (t+1)) (lowRunMass n d t)]
  exact Nat.add_le_add_right hc _

private theorem totalRunMass_pos (n t : ℕ) (hn : 2*(t+1) ≤ n) :
    0 < totalRunMass n t := by
  unfold totalRunMass
  have hmem : t+1 ∈ Icc 1 (n-1) := mem_Icc.mpr ⟨by omega,by omega⟩
  have hp : 0 < balancedRuns n t (t+1) := by
    unfold balancedRuns
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  exact hp.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hmem)

theorem lowRunMass_mono (n d t r : ℕ) (hn : 2*d<n) (htr : t ≤ r) (hr : 2*(r+1) ≤ n) :
    lowRunMass n d r * totalRunMass n t ≤ lowRunMass n d t * totalRunMass n r := by
  induction r, htr using Nat.le_induction with
  | base => exact le_rfl
  | succ r htr ih =>
      have hp := ih (by omega)
      have hq := lowRunMass_succ n d r hn
      apply Nat.le_of_mul_le_mul_left (c := totalRunMass n r) _ (totalRunMass_pos n r (by omega))
      calc
        _ = (lowRunMass n d (r+1) * totalRunMass n r) * totalRunMass n t := by ring
        _ ≤ (lowRunMass n d r * totalRunMass n (r+1)) * totalRunMass n t :=
          Nat.mul_le_mul_right _ hq
        _ = (lowRunMass n d r * totalRunMass n t) * totalRunMass n (r+1) := by ring
        _ ≤ (lowRunMass n d t * totalRunMass n r) * totalRunMass n (r+1) :=
          Nat.mul_le_mul_right _ hp
        _ = _ := by ring


end RunCounts
end


section
-- AlternatingFibers
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

def jumpClass (m j : ℕ) : Finset (Word (m+1)) := univ.filter fun x => jumps x = j

def jumpBall (m d j : ℕ) : Finset (Word (m+1)) :=
  (jumpClass m j).filter fun x => hammingDist x (fun _ => 0) ≤ d

private theorem jump_pos_weight {m : ℕ} (x : Word (m+1)) (hj : 0 < jumps x) :
    0 < hammingDist x (fun _ => 0) ∧ hammingDist x (fun _ => 0) ≤ m := by
  unfold hammingDist
  let S : Finset (Fin (m+1)) := univ.filter fun i => x i ≠ 0
  change 0 < S.card ∧ S.card ≤ m
  have hnot_const (b : Fin 2) : ¬ ∀ i, x i = b := by
    intro hh
    have e : x = fun _ => b := funext hh
    rw [e, adjacent_sum] at hj
    simp at hj
  have h0 := not_forall.mp (hnot_const 0)
  have h1 := not_forall.mp (hnot_const 1)
  obtain ⟨i,hi⟩ := h0
  obtain ⟨j,hj⟩ := h1
  have hS : S ⊂ univ := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨subset_univ _, ?_⟩
    intro e
    have hmem : j ∈ S := e.symm ▸ mem_univ j
    have hj0 : x j = 0 := by
      generalize x j = a at *
      fin_cases a <;> simp_all
    simp [S,hj0] at hmem
  have hcard := card_lt_card hS
  simp only [card_univ, Fintype.card_fin] at hcard
  exact ⟨card_pos.mpr ⟨i,by simp [S,hi]⟩,by omega⟩

private theorem jumpBall_sum (m d j : ℕ) (hj : 0 < j) :
    (jumpBall m d j).card = ∑ w ∈ Icc 1 d, (weightJumpClass m w j).card := by
  classical
  let wt (x : Word (m+1)) : ℕ := hammingDist x (fun _ => 0)
  calc
    (jumpBall m d j).card = ((jumpClass m j).filter fun x => wt x ∈ Icc 1 d).card := by
      congr 1
      ext x
      simp only [jumpBall, mem_filter, mem_Icc, jumpClass, mem_univ, true_and]
      constructor
      · rintro ⟨he,hx⟩
        exact ⟨he,(jump_pos_weight x (he.symm ▸ hj)).1,hx⟩
      · rintro ⟨he,_,hx⟩
        exact ⟨he,hx⟩
    _ = _ := by
      rw [← sum_card_fiberwise_eq_card_filter]
      apply sum_congr rfl
      intro w _
      congr 1
      ext x
      simp only [jumpClass, weightJumpClass, mem_filter, mem_univ, true_and, wt]
      omega

private theorem jumpBall_full (m j : ℕ) (hj : 0 < j) :
    jumpBall m m j = jumpClass m j := by
  ext x
  simp only [jumpBall, mem_filter, jumpClass, mem_univ, true_and, and_iff_left_iff_imp]
  intro h
  exact (jump_pos_weight x (h.symm ▸ hj)).2

private def classScale (j : ℕ) : ℕ := if j % 2 = 1 then 1 else (j-1)/2+1
private def runScale (m j : ℕ) : ℕ := if j % 2 = 1 then 2 else m+1-j

private theorem classScale_pos (j : ℕ) : 0 < classScale j := by
  unfold classScale
  split <;> omega

private theorem jumpBall_scale (m d j : ℕ) (hd : d ≤ m) (hj : 0 < j) :
    classScale j * (jumpBall m d j).card =
      runScale m j * lowRunMass (m+1) d ((j-1)/2) := by
  rw [jumpBall_sum m d j hj, lowRunMass, mul_sum, mul_sum]
  apply sum_congr rfl
  intro w hw
  simp only [mem_Icc] at hw
  have wpos : 0 < w := by omega
  have wlt : w < m+1 := by omega
  let t := (j-1)/2
  rcases em (j%2=1) with ho|he
  · have h : j = 2*t+1 := by dsimp [t]; omega
    simp only [classScale, runScale, if_pos ho, Nat.one_mul]
    conv_lhs => rw [h]
    exact weightJumpClass_odd m w t wpos wlt
  · have h : j = 2*t+2 := by dsimp [t]; omega
    simp only [classScale, runScale, if_neg he]
    conv_lhs => arg 2; rw [h]
    have hr := weightJumpClass_even_scaled m w t wpos wlt
    change (t+1) * (weightJumpClass m w (2*t+2)).card =
      (m+1-j) * balancedRuns (m+1) t w
    simpa only [← h] using hr

private theorem jumpClass_scale (m j : ℕ) (hj : 0 < j) :
    classScale j * (jumpClass m j).card =
      runScale m j * totalRunMass (m+1) ((j-1)/2) := by
  have h := jumpBall_scale m m j le_rfl hj
  simpa only [jumpBall_full m j hj, totalRunMass, lowRunMass, Nat.add_sub_cancel] using h

/-- The proportion of words in a ball about a constant is anti-monotone in
the prescribed positive number of jumps. -/
theorem jumpBall_normalized_mono (m d i j : ℕ) (hd : 2*d < m+1)
    (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ m) :
    (jumpBall m d j).card * (jumpClass m i).card ≤
      (jumpBall m d i).card * (jumpClass m j).card := by
  have h := lowRunMass_mono (m+1) d ((i-1)/2) ((j-1)/2) hd (by omega) (by omega)
  have hp : 0 < classScale i * classScale j := Nat.mul_pos (classScale_pos i) (classScale_pos j)
  have hdi := jumpBall_scale m d i (by omega) hi
  have hdj := jumpBall_scale m d j (by omega) (by omega)
  have hci := jumpClass_scale m i hi
  have hcj := jumpClass_scale m j (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (classScale j * (jumpBall m d j).card) * (classScale i * (jumpClass m i).card) := by ring
    _ = (runScale m i * runScale m j) *
        (lowRunMass (m+1) d ((j-1)/2) * totalRunMass (m+1) ((i-1)/2)) := by rw [hdj,hci]; ring
    _ ≤ (runScale m i * runScale m j) *
        (lowRunMass (m+1) d ((i-1)/2) * totalRunMass (m+1) ((j-1)/2)) :=
      Nat.mul_le_mul_left _ h
    _ = (classScale i * (jumpBall m d i).card) * (classScale j * (jumpClass m j).card) := by
      rw [hdi,hcj]
      ring
    _ = _ := by ring


end RunCounts
end


section
-- DistanceShell
open Finset OMA.S_mo_491521

namespace RunCounts

private def allBits (n : ℕ) : Word n ≃ Word n where
  toFun x := fun i => x i+1
  invFun x := fun i => x i+1
  left_inv x := by
    funext i
    change (x i+1)+1=x i
    generalize x i=b
    fin_cases b <;> decide
  right_inv x := by
    funext i
    change (x i+1)+1=x i
    generalize x i=b
    fin_cases b <;> decide

private theorem distance_antipodes {n : ℕ} (x y : Word n) :
    hammingDist x y + hammingDist (allBits n x) y = n := by
  have he (i : Fin n) : (allBits n x i ≠ y i) ↔ ¬(x i ≠ y i) := by
    change x i+1≠y i ↔ ¬(x i≠y i)
    generalize x i=a
    generalize y i=b
    fin_cases a <;> fin_cases b <;> decide
  have hfilter : (univ.filter (fun i => allBits n x i ≠ y i)) =
      univ.filter (fun i => ¬(x i ≠ y i)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,he]
  unfold hammingDist
  rw [hfilter,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

/-- The middle-distance layer of words obeying the jump cutoff. -/
def middleShell (n k d : ℕ) (y : Word n) : ℕ :=
  (univ.filter (fun x : Word n =>
    jumps x≤k ∧ d < hammingDist x y ∧ hammingDist x y < n-d)).card

theorem volume_middle_partition (n k d : ℕ) (y : Word n) (hd : 2*d < n) :
    2*volume n k d y + middleShell n k d y =
      (univ.filter (fun x : Word n => jumps x≤k)).card := by
  cases n with
  | zero => omega
  | succ m =>
    let T := univ.filter (fun x : Word (m+1) => jumps x≤k)
    let P (x : Word (m+1)) := hammingDist x y≤d
    let Q (x : Word (m+1)) := m+1-d≤hammingDist x y
    have hs := card_filter_add_card_filter_not (s:=T) P
    have hr := card_filter_add_card_filter_not (s:=T.filter fun x => ¬P x) Q
    have ha : (T.filter (fun x => ¬P x)).filter Q = T.filter Q := by
      ext x
      simp only [T,P,Q,mem_filter,mem_univ,true_and]
      omega
    have hb : ((T.filter (fun x => ¬P x)).filter (fun x => ¬Q x)).card =
        middleShell (m+1) k d y := by
      unfold middleShell
      congr 1
      ext x
      simp [T,P,Q,and_assoc]
      omega
    have hc : (T.filter P).card = volume (m+1) k d y := by
      unfold volume
      simp only [T,P,filter_filter]
    have hpair : (T.filter P).card = (T.filter Q).card := by
      apply card_equiv (allBits (m+1))
      intro x
      have he := distance_antipodes x y
      have hj : jumps (allBits (m+1) x) = jumps x := jumps_complement x
      simp only [T,P,Q,mem_filter,mem_univ,true_and,hj]
      omega
    rw [ha,hb] at hr
    change 2*volume (m+1) k d y + middleShell (m+1) k d y = T.card
    omega

theorem volume_middle_dual (n k d : ℕ) (y : Word n) (hd : 2*d < n) :
    volume n k d y ≤ volume n k d (fun _=>1) ↔
      middleShell n k d (fun _=>1) ≤ middleShell n k d y := by
  have hy := volume_middle_partition n k d y hd
  have h1 := volume_middle_partition n k d (fun _=>1) hd
  omega

theorem volume_at_odd_half (k d : ℕ) (y z : Word (2*d+1)) :
    volume (2*d+1) k d y = volume (2*d+1) k d z := by
  have hzero (w : Word (2*d+1)) : middleShell (2*d+1) k d w=0 := by
    unfold middleShell
    rw [card_eq_zero,filter_eq_empty_iff]
    intro x _ hx
    omega
  have hy := volume_middle_partition (2*d+1) k d y (by omega)
  have hz := volume_middle_partition (2*d+1) k d z (by omega)
  rw [hzero y] at hy
  rw [hzero z] at hz
  omega

theorem volume_at_even_half_iff (k d : ℕ) (y : Word (2*d+2)) :
    volume (2*d+2) k d y ≤ volume (2*d+2) k d (fun _=>1) ↔
      (univ.filter (fun x : Word (2*d+2) =>
        jumps x≤k ∧ hammingDist x (fun _=>1)=d+1)).card ≤
      (univ.filter (fun x : Word (2*d+2) =>
        jumps x≤k ∧ hammingDist x y=d+1)).card := by
  have he (w : Word (2*d+2)) : middleShell (2*d+2) k d w =
      (univ.filter (fun x : Word (2*d+2) => jumps x≤k ∧ hammingDist x w=d+1)).card := by
    unfold middleShell
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [volume_middle_dual _ _ _ _ (by omega),he,he]

/-- At even near-half radius, the first cutoff below the known two diagonal
strips is a central sphere comparison involving only three jumps. -/
theorem cutoff_three_central_shell_iff (d : ℕ) (hd : 2≤d) (y : Word (2*d+2)) :
    volume (2*d+2) (2*d-3) d y ≤ volume (2*d+2) (2*d-3) d (fun _=>1) ↔
      (univ.filter (fun x : Word (2*d+2) =>
        jumps x≤3 ∧ hammingDist x (alternatingToggle y)=d+1)).card ≤
      (univ.filter (fun x : Word (2*d+2) =>
        jumps x≤3 ∧ hammingDist x (alternatingToggle (fun _=>1))=d+1)).card := by
  have hr : (2*d+1)-1-(2*d-3)=3 := by omega
  have hD := alternatingToggle_volume_dual (m:=2*d+1) (k:=2*d-3) (d:=d) (by omega) y
  rw [hr] at hD
  have hD' :
      volume (2*d+2) (2*d-3) d y ≤ volume (2*d+2) (2*d-3) d (fun _=>1) ↔
      volume (2*d+2) 3 d (alternatingToggle (fun _=>1)) ≤
        volume (2*d+2) 3 d (alternatingToggle y) := hD
  rw [hD']
  have ha := volume_middle_partition (2*d+2) 3 d
    (alternatingToggle (fun _=>1)) (by omega)
  have hb := volume_middle_partition (2*d+2) 3 d (alternatingToggle y) (by omega)
  have he (w : Word (2*d+2)) : middleShell (2*d+2) 3 d w =
      (univ.filter (fun x : Word (2*d+2) => jumps x≤3 ∧ hammingDist x w=d+1)).card := by
    unfold middleShell
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [he] at ha hb
  omega

/-- Central layers at exactly three jumps cannot be compared separately
from the lower jump counts, even for a pair of centers tied cumulatively. -/
theorem central_shell_requires_cumulative_counts :
    (univ.filter (fun x : Word 6 =>
      jumps x=3 ∧ hammingDist x (![0,0,0,0,1,0] : Word 6)=3)).card = 10 ∧
    (univ.filter (fun x : Word 6 =>
      jumps x=3 ∧ hammingDist x (![1,0,1,0,1,0] : Word 6)=3)).card = 4 ∧
    middleShell 6 3 2 (![0,0,0,0,1,0] : Word 6) = 18 ∧
    middleShell 6 3 2 (![1,0,1,0,1,0] : Word 6) = 18 := by
  decide


end RunCounts
end


section
-- BlockCharge
namespace RunCounts.ThreeShell

/-- A block's endpoints are consecutive heights, represented by their sum
and by the signed change from the first to the second. Heights are
centered at half of the walk's total. -/
def admissible (p u e : ℤ) : Prop :=
  (e = 1 ∨ e = -1) ∧ (u-e) % 4 = p

def near (u : ℤ) : Prop := u = 1 ∨ u = -1

def excess (u v e f : ℤ) : Prop :=
  (v = 2*e+1 ∨ v = 2*e-1) ∧ (u = -2*f+1 ∨ u = -2*f-1)

theorem excess_classification {p u v e f : ℤ}
    (hu : admissible p u e) (hv : admissible p v f)
    (hp : p = 0 ∨ p = 2) (hx : excess u v e f) :
    (p = 0 ∧ ((u = -3 ∧ v = 1) ∨ (u = -1 ∧ v = -3) ∨
       (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = -1))) ∨
    (p = 2 ∧ ((u = -3 ∧ v = -1) ∨ (u = -1 ∧ v = 3) ∨
       (u = 1 ∧ v = -3) ∨ (u = 3 ∧ v = 1))) := by
  rcases hu with ⟨he,heu⟩
  rcases hv with ⟨hf,hfv⟩
  rcases hx with ⟨hhv,hhu⟩
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    rcases hhv with hv | hv <;> rcases hhu with hu | hu <;>
    subst u <;> subst v <;> norm_num at * <;> omega

theorem excess_unique_far {p u v e f : ℤ}
    (hu : admissible p u e) (hv : admissible p v f)
    (hp : p = 0 ∨ p = 2) (hx : excess u v e f) :
    (near u ∧ ¬near v) ∨ (¬near u ∧ near v) := by
  have h := excess_classification hu hv hp hx
  unfold near
  omega

theorem deficient_left {p u v w e f g : ℤ}
    (hu : admissible p u e) (hv : admissible p v f) (hw : admissible p w g)
    (hp : p = 0 ∨ p = 2) (hn : ¬near u) (h₁ : excess u v e f) (h₂ : excess u w e g) :
    u-v+w = 3 ∨ u-v+w = -3 := by
  have h₁ := excess_classification hu hv hp h₁
  have h₂ := excess_classification hu hw hp h₂
  unfold near at hn
  omega

theorem deficient_middle {p u v w e f g : ℤ}
    (hu : admissible p u e) (hv : admissible p v f) (hw : admissible p w g)
    (hp : p = 0 ∨ p = 2) (hn : ¬near v) (h₁ : excess u v e f) (h₂ : excess v w f g) :
    u-v+w = 3 ∨ u-v+w = -3 := by
  have h₁ := excess_classification hu hv hp h₁
  have h₂ := excess_classification hv hw hp h₂
  unfold near at hn
  omega

theorem deficient_right {p u v w e f g : ℤ}
    (hu : admissible p u e) (hv : admissible p v f) (hw : admissible p w g)
    (hp : p = 0 ∨ p = 2) (hn : ¬near w) (h₁ : excess u w e g) (h₂ : excess v w f g) :
    u-v+w = 3 ∨ u-v+w = -3 := by
  have h₁ := excess_classification hu hw hp h₁
  have h₂ := excess_classification hv hw hp h₂
  unfold near at hn
  omega

/-- The eight assignments in three occupied blocks have binomial
multiplicities determined by the signed sum of the block midpoints. -/
def assignmentCount (a : ℤ) : ℕ :=
  (if a=-3 then 1 else 0) + (if a=-1 then 3 else 0) +
  (if a=1 then 3 else 0) + (if a=3 then 1 else 0)

theorem assignment_bound (a : ℤ) : assignmentCount a ≤ 3 := by
  unfold assignmentCount
  split_ifs <;> omega

theorem assignment_deficit {a : ℤ} (ha : a = 3 ∨ a = -3) :
    assignmentCount a = 1 := by rcases ha with rfl | rfl <;> decide

/-- One far block loses one singleton, and every pair of its excess
neighbors supplies two units of deficit from a distinct triple. -/
theorem local_charge (t : ℕ) : t ≤ 1 + t*(t-1) := by
  rcases t with _ | _ | t
  · decide
  · decide
  · have h : t ≤ t*(t+1) := by nlinarith
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    nlinarith


end RunCounts.ThreeShell
end


section
-- EdgeCharge
open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A triple is charged only when it contains a far vertex and two
different near vertices joined to it by excess edges. -/
def chargedTriples (E : Finset (α × α)) : Finset (Finset α) := by
  classical
  exact (univ.powersetCard 3).filter (fun t =>
    ∃ f a b : α, (f,a) ∈ E ∧ (f,b) ∈ E ∧ t = {f,a,b})

/-- Charge the first excess edge at each far vertex to the singleton
at that vertex. Charge each other edge to the triple formed with the
first neighbor. The far vertex is recoverable from the triple. -/
theorem excess_edge_bound (F : Finset α) (E : Finset (α × α))
    (hF : ∀ e ∈ E, e.1 ∈ F ∧ e.2 ∉ F) :
    E.card ≤ F.card + (chargedTriples E).card := by
  classical
  let first (f : α) := if h : ∃ a : α, (f,a) ∈ E then Classical.choose h else f
  have hf (f a : α) (he : (f,a) ∈ E) : (f,first f) ∈ E := by
    have h : ∃ z : α, (f,z) ∈ E := ⟨a,he⟩
    simp only [first,dif_pos h]
    exact Classical.choose_spec h
  let charge (e : α × α) : α ⊕ Finset α :=
    if e.2 = first e.1 then Sum.inl e.1 else Sum.inr {e.1,first e.1,e.2}
  have hm : Set.MapsTo charge ↑E ↑(F.disjSum (chargedTriples E)) := by
    intro e he
    have hFar := (hF e he).1
    have hNear := (hF e he).2
    have hFirst := (hF (e.1,first e.1) (hf e.1 e.2 he)).2
    change charge e ∈ F.disjSum (chargedTriples E)
    by_cases h : e.2 = first e.1
    · simpa [charge,h] using hFar
    · have h₁ : e.1 ≠ first e.1 := fun eq => hFirst (eq ▸ hFar)
      have h₂ : e.1 ≠ e.2 := fun eq => hNear (eq ▸ hFar)
      have hc : ({e.1,first e.1,e.2} : Finset α).card = 3 := by
        rw [card_insert_of_notMem (by simp [h₁,h₂]),card_pair (Ne.symm h)]
      simp only [charge,h,if_false,mem_disjSum,chargedTriples,mem_filter,mem_powersetCard,subset_univ,
        true_and]
      exact Or.inr ⟨_,⟨hc,e.1,first e.1,e.2,hf e.1 e.2 he,he,rfl⟩,rfl⟩
  have hi : Set.InjOn charge ↑E := by
    rintro ⟨f,a⟩ hfa ⟨g,b⟩ hgb hEq
    have ⟨hFar,ha⟩ := hF (f,a) hfa
    have ⟨hGar,hb⟩ := hF (g,b) hgb
    have hFirstG := (hF (g,first g) (hf g b hgb)).2
    by_cases h₁ : a = first f <;> by_cases h₂ : b = first g
    · have h : f = g := by simpa [charge,h₁,h₂] using hEq
      subst g
      exact Prod.ext rfl (h₁.trans h₂.symm)
    · simp [charge,h₁,h₂] at hEq
    · simp [charge,h₁,h₂] at hEq
    · have hset : ({f,first f,a} : Finset α) = {g,first g,b} := by
        simpa [charge,h₁,h₂] using hEq
      have hmem : f ∈ ({g,first g,b} : Finset α) := hset ▸ mem_insert_self _ _
      simp only [mem_insert,mem_singleton] at hmem
      rcases hmem with rfl | h | h
      · have hmem : a ∈ ({f,first f,b} : Finset α) := hset ▸ (by simp : a ∈ ({f,first f,a} : Finset α))
        have hne : a ≠ f := fun eq => ha (eq ▸ hFar)
        simp only [mem_insert,mem_singleton,hne,h₁,false_or] at hmem
        exact Prod.ext rfl hmem
      · exact (hFirstG (h ▸ hFar)).elim
      · exact (hb (h ▸ hFar)).elim
  simpa only [card_disjSum] using card_le_card_of_injOn charge hm hi


end RunCounts.ThreeShell
end


section
-- BlockBound
open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [DecidableEq α]

def excessPairs (E : Finset (α × α)) : Finset (Finset α) :=
  E.image fun e => ({e.1,e.2} : Finset α)

private theorem excessPairs_card (F : Finset α) (E : Finset (α × α))
    (hh : ∀ e ∈ E, e.1 ∈ F ∧ e.2 ∉ F) :
    (excessPairs E).card = E.card := by
  unfold excessPairs
  apply card_image_of_injOn
  rintro ⟨f,a⟩ he ⟨g,b⟩ he' h
  change ({f,a} : Finset α) = {g,b} at h
  obtain ⟨hf,ha⟩ := hh (f,a) he
  obtain ⟨_,hb⟩ := hh (g,b) he'
  have hm : f ∈ ({g,b} : Finset α) := h ▸ mem_insert_self _ _
  rcases mem_insert.mp hm with hfg | hfb
  · subst g
    have h' : a ∈ ({f,b} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self a)
    have hne : a ≠ f := fun e => ha (e ▸ hf)
    have hab : a = b := by simpa [hne] using h'
    exact Prod.ext rfl hab
  · exact (hb ((mem_singleton.mp hfb) ▸ hf)).elim

private theorem excessPairs_subset (F : Finset α) (E : Finset (α × α))
    (hh : ∀ e ∈ E, e.1 ∈ F ∧ e.2 ∉ F) :
    excessPairs E ⊆ (univ : Finset α).powersetCard 2 := by
  intro s hs
  obtain ⟨e,he,rfl⟩ := mem_image.mp hs
  have ⟨hf,ha⟩ := hh e he
  have hne : e.1 ≠ e.2 := fun h => ha (h ▸ hf)
  exact mem_powersetCard.mpr ⟨subset_univ _,card_pair hne⟩

private theorem sum_indicator {β : Type} [DecidableEq β] (S T : Finset β) (h : S ⊆ T) :
    (∑ a ∈ T, if a ∈ S then (1 : ℕ) else 0)=S.card := by
  rw [← sum_filter]
  have ht : T.filter (fun a => a∈S)=S := by
    ext a
    simp only [mem_filter]
    exact ⟨And.right,fun ha => ⟨h ha,ha⟩⟩
  simp [ht]

/-- Three-cut counts are bounded by the contribution of a walk that
alternates between one height and its neighbor. Local excess weights
are paid for by unmatched one-cut slots and deficient triples. -/
theorem count_with_charges (F : Finset α) (E : Finset (α × α))
    (w₁ : α → ℕ) (w₂ w₃ : Finset α → ℕ)
    (orient : ∀ e ∈ E, e.1 ∈ F ∧ e.2 ∉ F)
    (h₁ : ∀ a, w₁ a + (if a ∈ F then 1 else 0) ≤ 1)
    (h₂ : ∀ s ∈ (univ : Finset α).powersetCard 2,
      w₂ s ≤ 1 + (if s ∈ excessPairs E then 1 else 0))
    (h₃ : ∀ s ∈ (univ : Finset α).powersetCard 3,
      w₃ s + (if s ∈ chargedTriples E then 1 else 0) ≤ 3) :
    (∑ a, w₁ a) +
      (∑ s ∈ (univ : Finset α).powersetCard 2, w₂ s) +
      (∑ s ∈ (univ : Finset α).powersetCard 3, w₃ s) ≤
    Fintype.card α + (Fintype.card α).choose 2 + 3*(Fintype.card α).choose 3 := by
  classical
  have hcharge := excess_edge_bound F E orient
  have hP := excessPairs_subset F E orient
  have hT : chargedTriples E ⊆ (univ : Finset α).powersetCard 3 :=
    filter_subset _ _
  have h1 := sum_le_sum (s := (univ : Finset α)) (fun a _ => h₁ a)
  rw [sum_add_distrib,sum_indicator F univ (subset_univ _)] at h1
  have h2 := sum_le_sum h₂
  rw [sum_add_distrib,sum_indicator _ _ hP,excessPairs_card F E orient] at h2
  have h3 := sum_le_sum h₃
  rw [sum_add_distrib,sum_indicator _ _ hT] at h3
  simp only [sum_const,nsmul_eq_mul,card_univ,card_powersetCard,mul_one,Nat.cast_id] at h1 h2 h3
  omega


end RunCounts.ThreeShell
end


section
-- ArrayBound
open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [LinearOrder α]

def holdsAt (u z : ℤ) : Prop := u=2*z+1 ∨ u=2*z-1

instance (u z : ℤ) : Decidable (holdsAt u z) := by unfold holdsAt; infer_instance

def pairCount (u v e f : ℤ) : ℕ :=
  (if holdsAt v e then 1 else 0) + (if holdsAt u (-f) then 1 else 0)

def singleWeight (u : ℤ) : ℕ := if holdsAt u 0 then 1 else 0

def pairWeight (u e : α → ℤ) (s : Finset α) : ℕ :=
  match s.sort with
  | [i,j] => pairCount (u i) (u j) (e i) (e j)
  | _ => 0

def tripleWeight (u : α → ℤ) (s : Finset α) : ℕ :=
  match s.sort with
  | [i,j,k] => assignmentCount (u i-u j+u k)
  | _ => 0

private def edge (u e : α → ℤ) (i j : α) : Prop :=
  if i < j then excess (u i) (u j) (e i) (e j)
  else excess (u j) (u i) (e j) (e i)

private theorem pairCount_excess {u v e f : ℤ} (h : excess u v e f) :
    pairCount u v e f = 2 := by
  have hv : holdsAt v e := h.1
  have hu : holdsAt u (-f) := by
    unfold holdsAt
    rcases h.2 with h | h
    · left; omega
    · right; omega
  simp [pairCount,hv,hu]

private theorem pairCount_nonexcess {u v e f : ℤ} (h : ¬excess u v e f) :
    pairCount u v e f ≤ 1 := by
  by_cases hv : holdsAt v e <;> by_cases hu : holdsAt u (-f)
  · apply False.elim
    apply h
    refine ⟨hv,?_⟩
    unfold holdsAt at hu
    omega
  all_goals simp [pairCount,hv,hu]

private theorem sort_pair {s : Finset α} {i j : α} (h : s.sort=[i,j]) :
    s = {i,j} ∧ i < j := by
  constructor
  · ext x
    rw [← mem_sort (· ≤ ·),h]
    simp
  · have ho := s.sortedLT_sort
    rw [h] at ho
    exact (List.pairwise_cons.mp ho.pairwise).1 j (by simp)

private theorem sort_triple {s : Finset α} {i j k : α} (h : s.sort=[i,j,k]) :
    s = {i,j,k} ∧ i < j ∧ i < k ∧ j < k := by
  constructor
  · ext x
    rw [← mem_sort (· ≤ ·),h]
    simp
  · have ho := s.sortedLT_sort
    rw [h] at ho
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho.pairwise
    exact ⟨ha j (by simp),ha k (by simp),(List.pairwise_cons.mp hb).1 k (by simp)⟩

theorem consecutive_block_bound (u e : α → ℤ) (p : ℤ)
    (hp : p=0 ∨ p=2) (hd : ∀ i, admissible p (u i) (e i)) :
    (∑ i, singleWeight (u i)) +
      (∑ s ∈ (univ : Finset α).powersetCard 2, pairWeight u e s) +
      (∑ s ∈ (univ : Finset α).powersetCard 3, tripleWeight u s) ≤
    Fintype.card α + (Fintype.card α).choose 2 + 3*(Fintype.card α).choose 3 := by
  classical
  let F := univ.filter (fun i : α => ¬near (u i))
  let E := (univ : Finset (α × α)).filter
    (fun a => ¬near (u a.1) ∧ near (u a.2) ∧ edge u e a.1 a.2)
  have hmem (f a : α) : (f,a)∈E ↔ ¬near (u f) ∧ near (u a) ∧ edge u e f a := by
    simp [E]
  have horient : ∀ a ∈ E, a.1∈F ∧ a.2∉F := by
    rintro ⟨f,a⟩ h
    obtain ⟨hf,ha,_⟩ := (hmem f a).mp h
    simp [F,hf,ha]
  apply count_with_charges F E (fun i => singleWeight (u i)) (pairWeight u e) (tripleWeight u) horient
  · intro i
    have he : holdsAt (u i) 0 ↔ near (u i) := by unfold holdsAt near; omega
    by_cases h : near (u i) <;> simp [F,h,he,singleWeight]
  · intro s hs
    have hlen : s.sort.length=2 := (length_sort _).trans (mem_powersetCard.mp hs).2
    obtain ⟨i,j,hsort⟩ := List.length_eq_two.mp hlen
    obtain ⟨hs',hij⟩ := sort_pair hsort
    simp only [pairWeight,hsort]
    by_cases h : excess (u i) (u j) (e i) (e j)
    · rw [pairCount_excess h]
      have he : s∈excessPairs E := by
        obtain ⟨hi,hj⟩ | ⟨hi,hj⟩ := excess_unique_far (hd i) (hd j) hp h
        · have hm : (j,i)∈E := (hmem j i).2 ⟨hj,hi,by simp [edge,not_lt_of_gt hij,h]⟩
          exact mem_image.mpr ⟨(j,i),hm,by rw [hs',pair_comm]⟩
        · have hm : (i,j)∈E := (hmem i j).2 ⟨hi,hj,by simp [edge,hij,h]⟩
          exact mem_image.mpr ⟨(i,j),hm,hs'.symm⟩
      simp [he]
    · have hh := pairCount_nonexcess h
      omega
  · intro s hs
    have hlen : s.sort.length=3 := (length_sort _).trans (mem_powersetCard.mp hs).2
    obtain ⟨i,j,k,hsort⟩ := List.length_eq_three.mp hlen
    obtain ⟨hs',hij,hik,hjk⟩ := sort_triple hsort
    simp only [tripleWeight,hsort]
    by_cases ht : s∈chargedTriples E
    · obtain ⟨f,a,b,hfa,hfb,hset⟩ := (mem_filter.mp ht).2
      have hf : ¬near (u f) := ((hmem f a).1 hfa).1
      have conn (x : α) (hx : x∈s) (hne : x≠f) : edge u e f x := by
        rw [hset] at hx
        simp only [mem_insert,mem_singleton,hne,false_or] at hx
        rcases hx with h | h
        · subst x
          exact ((hmem f a).1 hfa).2.2
        · subst x
          exact ((hmem f b).1 hfb).2.2
      have hfi : f∈({i,j,k} : Finset α) := by rw [← hs',hset]; simp
      simp only [mem_insert,mem_singleton] at hfi
      have hdef : u i-u j+u k=3 ∨ u i-u j+u k= -3 := by
        rcases hfi with h | h | h
        · subst f
          have ha := conn j (by simp [hs']) (ne_of_gt hij)
          have hb := conn k (by simp [hs']) (ne_of_gt hik)
          exact deficient_left (hd i) (hd j) (hd k) hp hf
            (by simpa [edge,hij] using ha) (by simpa [edge,hik] using hb)
        · subst f
          have ha := conn i (by simp [hs']) (ne_of_lt hij)
          have hb := conn k (by simp [hs']) (ne_of_gt hjk)
          exact deficient_middle (hd i) (hd j) (hd k) hp hf
            (by simpa [edge,not_lt_of_gt hij] using ha) (by simpa [edge,hjk] using hb)
        · subst f
          have ha := conn i (by simp [hs']) (ne_of_lt hik)
          have hb := conn j (by simp [hs']) (ne_of_lt hjk)
          exact deficient_right (hd i) (hd j) (hd k) hp hf
            (by simpa [edge,not_lt_of_gt hik] using ha)
            (by simpa [edge,not_lt_of_gt hjk] using hb)
      simp [ht,assignment_deficit hdef]
    · simpa [ht] using assignment_bound (u i-u j+u k)


end RunCounts.ThreeShell
end


section
-- SharpBlocks
open Finset

namespace RunCounts.ThreeShell

private def endpointOffset (b : Bool) : ℤ := if b then 1 else -1

/-- The algebraic weight used in the block bound is exactly the count
over the eight choices of one cut from each of three ordered blocks. -/
theorem assignmentCount_eq_choices (a : ℤ) :
    assignmentCount a = (univ.filter (fun b : Bool × Bool × Bool =>
      a+endpointOffset b.1-endpointOffset b.2.1+endpointOffset b.2.2=0)).card := by
  rw [card_filter]
  simp only [Fintype.sum_prod_type,Fintype.univ_bool,sum_pair (by decide : true≠false),
    endpointOffset,Bool.false_eq_true,if_false,if_true]
  unfold assignmentCount
  have h₁ : (a+1-1+1=0) ↔ a= -1 := by omega
  have h₂ : (a+1-1+(-1)=0) ↔ a=1 := by omega
  have h₃ : (a+1-(-1)+1=0) ↔ a= -3 := by omega
  have h₄ : (a+1-(-1)+(-1)=0) ↔ a= -1 := by omega
  have h₅ : (a+(-1)-1+1=0) ↔ a=1 := by omega
  have h₆ : (a+(-1)-1+(-1)=0) ↔ a=3 := by omega
  have h₇ : (a+(-1)-(-1)+1=0) ↔ a= -1 := by omega
  have h₈ : (a+(-1)-(-1)+(-1)=0) ↔ a=1 := by omega
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  split_ifs <;> omega

variable {α : Type} [Fintype α] [LinearOrder α]

/-- The bound on centered consecutive blocks is sharp for constant
midpoint sum 1 and constant forward step 1. -/
theorem alternating_block_count :
    (∑ _ : α, singleWeight 1) +
      (∑ s ∈ (univ : Finset α).powersetCard 2,
        pairWeight (fun _ => 1) (fun _ => 1) s) +
      (∑ s ∈ (univ : Finset α).powersetCard 3, tripleWeight (fun _ => 1) s) =
    Fintype.card α + (Fintype.card α).choose 2 + 3*(Fintype.card α).choose 3 := by
  have hpair : ∀ s ∈ (univ : Finset α).powersetCard 2,
      pairWeight (fun _ => 1) (fun _ => 1) s=1 := by
    intro s hs
    have hlen : s.sort.length=2 := (length_sort _).trans (mem_powersetCard.mp hs).2
    obtain ⟨i,j,h⟩ := List.length_eq_two.mp hlen
    simp only [pairWeight,h]
    decide
  have htriple : ∀ s ∈ (univ : Finset α).powersetCard 3,
      tripleWeight (fun _ => 1) s=3 := by
    intro s hs
    have hlen : s.sort.length=3 := (length_sort _).trans (mem_powersetCard.mp hs).2
    obtain ⟨i,j,k,h⟩ := List.length_eq_three.mp hlen
    simp only [tripleWeight,h]
    decide
  rw [sum_congr rfl hpair,sum_congr rfl htriple]
  have hs : singleWeight 1=1 := by decide
  simp [hs,card_powersetCard,Nat.mul_comm]


end RunCounts.ThreeShell
end


section
-- PrefixBlocks
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

def sign (b : Fin 2) : ℤ := if b=1 then 1 else -1

def walkHeight {n : ℕ} (y : Word n) (t : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < t then sign (y i) else 0

theorem sign_cases (b : Fin 2) : sign b=1 ∨ sign b= -1 := by
  fin_cases b <;> decide

theorem prefix_succ {n t : ℕ} (y : Word n) (ht : t < n) :
    walkHeight y (t+1) = walkHeight y t + sign (y ⟨t,ht⟩) := by
  let j : Fin n := ⟨t,ht⟩
  have hp (i : Fin n) : (if i.val < t+1 then sign (y i) else 0) =
      (if i.val < t then sign (y i) else 0) + (if i=j then sign (y j) else 0) := by
    by_cases h : i=j
    · subst i
      simp [j]
    · have hi : i.val ≠ t := fun hv => h (Fin.ext hv)
      have he : i.val < t+1 ↔ i.val < t := by omega
      simp [he,h]
  simp only [walkHeight,hp,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rfl

theorem prefix_mod_two {n : ℕ} (y : Word n) (t : ℕ) (ht : t≤n) :
    walkHeight y t % 2 = (t : ℤ) % 2 := by
  induction t with
  | zero => simp [walkHeight]
  | succ t ih =>
    have h := ih (by omega)
    rw [prefix_succ y (by omega)]
    rcases sign_cases (y ⟨t,by omega⟩) with hs | hs <;> rw [hs] <;> omega

def blockMidpointTwice {m : ℕ} (y : Word (2*m)) (i : Fin m) : ℤ :=
  walkHeight y (2*i.val) + walkHeight y (2*i.val+1) - walkHeight y (2*m)

def blockStep {m : ℕ} (y : Word (2*m)) (i : Fin m) : ℤ :=
  walkHeight y (2*i.val+1) - walkHeight y (2*i.val)

theorem prefix_blocks_admissible {m : ℕ} (y : Word (2*m)) :
    ∃ p : ℤ, (p=0 ∨ p=2) ∧
      ∀ i : Fin m, admissible p (blockMidpointTwice y i) (blockStep y i) := by
  have ht := prefix_mod_two y (2*m) (by omega)
  let p : ℤ := (-walkHeight y (2*m)) % 4
  have hp : p=0 ∨ p=2 := by dsimp [p]; omega
  refine ⟨p,hp,fun i => ?_⟩
  have hi := i.isLt
  have he := prefix_succ y (by omega : 2*i.val < 2*m)
  have hpar := prefix_mod_two y (2*i.val) (by omega)
  have hs := sign_cases (y ⟨2*i.val,by omega⟩)
  unfold admissible blockMidpointTwice blockStep
  constructor
  · omega
  · dsimp [p]
    omega

theorem prefix_consecutive_block_bound {m : ℕ} (y : Word (2*m)) :
    (∑ i : Fin m, singleWeight (blockMidpointTwice y i)) +
      (∑ s ∈ (univ : Finset (Fin m)).powersetCard 2,
        pairWeight (blockMidpointTwice y) (blockStep y) s) +
      (∑ s ∈ (univ : Finset (Fin m)).powersetCard 3,
        tripleWeight (blockMidpointTwice y) s) ≤ m + m.choose 2 + 3*m.choose 3 := by
  obtain ⟨p,hp,hd⟩ := prefix_blocks_admissible y
  simpa only [Fintype.card_fin] using
    consecutive_block_bound (blockMidpointTwice y) (blockStep y) p hp hd

theorem signed_correlation {n : ℕ} (x y : Word n) :
    (∑ i, sign (x i)*sign (y i)) = (n : ℤ) - 2*hammingDist x y := by
  have he (i : Fin n) : sign (x i)*sign (y i) =
      1-2*(if x i≠y i then (1 : ℤ) else 0) := by
    generalize x i=a
    generalize y i=b
    fin_cases a <;> fin_cases b <;> decide
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← mul_sum,hammingDist,card_filter,Nat.cast_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

def cutOne {n : ℕ} (a : ℕ) : Word n :=
  fun i => if i.val < a then 1 else 0

def cutThree {n : ℕ} (a b c : ℕ) : Word n :=
  fun i => if i.val < a ∨ (b ≤ i.val ∧ i.val < c) then 1 else 0

theorem cutOne_central {m : ℕ} (y : Word (2*m)) (a : ℕ) :
    hammingDist (cutOne a) y=m ↔ 2*walkHeight y a=walkHeight y (2*m) := by
  have hc := signed_correlation (cutOne a) y
  have he (i : Fin (2*m)) : sign (cutOne a i)*sign (y i) =
      2*(if i.val < a then sign (y i) else 0)-sign (y i) := by
    unfold cutOne
    split_ifs <;> simp only [show sign 1=1 by decide,show sign 0= -1 by decide] <;> omega
  have ht : walkHeight y (2*m) = ∑ i, sign (y i) := by simp [walkHeight]
  simp only [he,sum_sub_distrib,←mul_sum,←ht] at hc
  change 2*walkHeight y a-walkHeight y (2*m) = _ at hc
  omega

theorem cutThree_central {m : ℕ} (y : Word (2*m)) {a b c : ℕ}
    (hab : a≤b) (hbc : b≤c) :
    hammingDist (cutThree a b c) y=m ↔
      2*(walkHeight y a-walkHeight y b+walkHeight y c)=walkHeight y (2*m) := by
  have hc := signed_correlation (cutThree a b c) y
  have he (i : Fin (2*m)) : sign (cutThree a b c i)*sign (y i) =
      2*((if i.val < a then sign (y i) else 0) -
        (if i.val < b then sign (y i) else 0) +
        (if i.val < c then sign (y i) else 0))-sign (y i) := by
    unfold cutThree
    split_ifs <;> simp only [show sign 1=1 by decide,show sign 0= -1 by decide] <;> omega
  have ht : walkHeight y (2*m) = ∑ i, sign (y i) := by simp [walkHeight]
  simp only [he,sum_sub_distrib,sum_add_distrib,←mul_sum,←ht] at hc
  change 2*(walkHeight y a-walkHeight y b+walkHeight y c)-walkHeight y (2*m) = _ at hc
  omega


end RunCounts.ThreeShell
end


section
-- LastZero
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

/-- On the middle shell complementation pairs a word ending in zero
with a word ending in one. -/
theorem central_shell_twice_last_zero (r k : ℕ) (y : Word (2*r+2)) :
    (univ.filter (fun x : Word (2*r+2) =>
      jumps x≤k ∧ hammingDist x y=r+1)).card =
    2*(univ.filter (fun x : Word (2*r+2) =>
      jumps x≤k ∧ hammingDist x y=r+1 ∧ x (Fin.last (2*r+1))=0)).card := by
  classical
  let C := univ.filter (fun x : Word (2*r+2) => jumps x≤k ∧ hammingDist x y=r+1)
  let zeroEnd (x : Word (2*r+2)) := x (Fin.last (2*r+1))=0
  let E : Word (2*r+2) ≃ Word (2*r+2) :=
    ⟨fun x i => x i+1,fun x i => x i+1,
      by intro x; funext i; change (x i+1)+1=x i; generalize x i=b; fin_cases b <;> decide,
      by intro x; funext i; change (x i+1)+1=x i; generalize x i=b; fin_cases b <;> decide⟩
  have hpair : (C.filter zeroEnd).card =
      (C.filter (fun x => ¬zeroEnd x)).card := by
    apply card_equiv E
    intro x
    have hJ : jumps (E x) = jumps x := jumps_complement x
    have hS (b : Fin 2) : sign (b+1) = -sign b := by fin_cases b <;> decide
    have he (i : Fin (2*r+2)) :
        sign (E x i)*sign (y i) = -(sign (x i)*sign (y i)) := by
      change sign (x i+1)*sign (y i) = _
      rw [hS,neg_mul]
    have hX := signed_correlation x y
    have hY := signed_correlation (E x) y
    simp only [he,sum_neg_distrib] at hY
    have hD : hammingDist (E x) y=r+1 ↔ hammingDist x y=r+1 := by omega
    have hlast : ¬zeroEnd (E x) ↔ zeroEnd x := by
      change ¬x (Fin.last (2*r+1))+1=0 ↔ x (Fin.last (2*r+1))=0
      generalize x (Fin.last (2*r+1))=b
      fin_cases b <;> decide
    simp only [C,mem_filter,mem_univ,true_and,hJ,hD,hlast]
  have hs := card_filter_add_card_filter_not (s:=C) zeroEnd
  have hh : C.filter zeroEnd = univ.filter (fun x : Word (2*r+2) =>
      jumps x≤k ∧ hammingDist x y=r+1 ∧ x (Fin.last (2*r+1))=0) := by
    ext x
    simp [C,zeroEnd,and_assoc]
  change C.card=_
  rw [←hh]
  omega


end RunCounts.ThreeShell
end


section
-- AlternatingPrefix
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

private theorem alternating_sign {n : ℕ} (i : Fin n) :
    sign (alternatingToggle (fun _ : Fin n => 1) i) =
      (if i.val%2=0 then 1 else -1) := by
  have h : i.val%2=0 ∨ i.val%2=1 := by omega
  generalize hd : (⟨i.val%2,Nat.mod_lt _ (by decide)⟩ : Fin 2)=b
  have hv : b.val=i.val%2 := by rw [←hd]
  change sign (1+(⟨i.val%2,Nat.mod_lt _ (by decide)⟩ : Fin 2))=_
  rw [hd]
  fin_cases b
  · have he : i.val%2=0 := by simpa using hv.symm
    simp [he,sign]
  · have he : i.val%2=1 := by simpa using hv.symm
    simp [he,sign]

theorem alternating_walk_height {n t : ℕ} (ht : t≤n) :
    walkHeight (alternatingToggle (fun _ : Fin n => 1)) t=(t : ℤ)%2 := by
  induction t with
  | zero => simp [walkHeight]
  | succ t ih =>
    have h := ih (by omega)
    rw [prefix_succ _ (by omega),h,alternating_sign]
    simp only [Fin.val_mk]
    split_ifs <;> omega

theorem prefix_blocks_alternating {m : ℕ} (i : Fin m) :
    blockMidpointTwice (alternatingToggle (fun _ : Fin (2*m) => 1)) i=1 ∧
    blockStep (alternatingToggle (fun _ : Fin (2*m) => 1)) i=1 := by
  have hi := i.isLt
  have h₀ := alternating_walk_height (show 2*i.val≤2*m by omega)
  have h₁ := alternating_walk_height (show 2*i.val+1≤2*m by omega)
  have h₂ := alternating_walk_height (show 2*m≤2*m by omega)
  unfold blockMidpointTwice blockStep
  rw [h₀,h₁,h₂]
  omega


end RunCounts.ThreeShell
end


section
-- CutWords
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts.ThreeShell

/-- Traverse from the final zero, flipping once for every cut strictly ahead. -/
def wordOfCuts {n : ℕ} (T : Finset (Fin n)) : Word n :=
  fun i => ⟨(T.filter (i < ·)).card % 2, Nat.mod_lt _ (by decide)⟩

theorem wordOfCuts_last {q : ℕ} (T : Finset (Fin (q+1))) :
    wordOfCuts T (Fin.last q) = 0 := by
  apply Fin.ext
  have h : T.filter (Fin.last q < ·) = ∅ := by
    ext i
    simp [not_lt_of_ge (Fin.le_last i)]
  simp [wordOfCuts,h]

theorem wordOfCuts_change {q : ℕ} (T : Finset (Fin (q+1))) (i : Fin q) :
    wordOfCuts T i.castSucc ≠ wordOfCuts T i.succ ↔ i.succ ∈ T := by
  let A := T.filter (i.castSucc < ·)
  let B := T.filter (i.succ < ·)
  have hfilter : A.erase i.succ = B := by
    ext j
    simp only [A,B,mem_filter,mem_erase]
    constructor <;> intro h
    · obtain ⟨hj,ht,hlt⟩ := h
      refine ⟨ht,?_⟩
      have hne : j.val ≠ i.succ.val := fun hv => hj (Fin.ext hv)
      change i.val < j.val at hlt
      change i.val+1 < j.val
      change j.val ≠ i.val+1 at hne
      omega
    · obtain ⟨ht,hlt⟩ := h
      have hn : j ≠ i.succ := ne_of_gt hlt
      refine ⟨hn,ht,?_⟩
      change i.val+1 < j.val at hlt
      change i.val < j.val
      omega
  have ham : i.succ∈A ↔ i.succ∈T := by
    have hi : i.castSucc < i.succ := by change i.val < i.val+1; omega
    simp [A,hi]
  change _ ↔ _
  rw [← Fin.val_ne_iff]
  change A.card%2 ≠ B.card%2 ↔ i.succ∈T
  by_cases h : i.succ∈T
  · have hc := card_erase_add_one (ham.mpr h)
    rw [hfilter] at hc
    simp only [h,iff_true]
    omega
  · have hc : A.erase i.succ = A := erase_eq_of_notMem (ham.not.mpr h)
    rw [←hfilter,hc]
    simp [h]

/-- Several words can share the same set of transitions only if their final bits differ. -/
theorem word_eq_of_last_and_changes {q : ℕ} {x y : Word (q+1)}
    (hl : x (Fin.last q) = y (Fin.last q))
    (he : ∀ i : Fin q, x i.castSucc ≠ x i.succ ↔ y i.castSucc ≠ y i.succ) :
    x=y := by
  have hp (a b c : Fin 2) (h : (a≠c) ↔ (b≠c)) : a=b := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have back (r : ℕ) (hr : r≤q) : x ⟨q-r,by omega⟩ = y ⟨q-r,by omega⟩ := by
    induction r with
    | zero => exact hl
    | succ r ih =>
      let i : Fin q := ⟨q-r-1,by omega⟩
      have hv : i.succ = ⟨q-r,by omega⟩ := Fin.ext (by simp [i]; omega)
      have hprev : i.castSucc = ⟨q-(r+1),by omega⟩ := Fin.ext (by simp [i]; omega)
      have hs : x i.succ=y i.succ := hv ▸ ih (by omega)
      have hn := he i
      rw [← hs] at hn
      exact hprev ▸ hp _ _ _ hn
  funext i
  have hi := i.isLt
  have h := back (q-i.val) (by omega)
  have hidx : (⟨q-(q-i.val),by omega⟩ : Fin (q+1))=i := Fin.ext (by change q-(q-i.val)=i.val; omega)
  rwa [hidx] at h

/-- The internal cuts of a word are its changing transitions, shifted to
the position after the boundary. -/
def internalCuts {q : ℕ} (x : Word (q+1)) : Finset (Fin (q+1)) :=
  (univ.filter (fun i : Fin q => x i.castSucc≠x i.succ)).map (Fin.succEmb q)

theorem internalCuts_mem_succ {q : ℕ} (x : Word (q+1)) (i : Fin q) :
    i.succ∈internalCuts x ↔ x i.castSucc≠x i.succ := by
  unfold internalCuts
  simp

theorem internalCuts_zero {q : ℕ} (x : Word (q+1)) : 0∉internalCuts x := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  have he := congrArg Fin.val hi
  change i.val+1=0 at he
  omega

theorem internalCuts_card {q : ℕ} (x : Word (q+1)) :
    (internalCuts x).card=jumps x := by
  rw [internalCuts,card_map,card_filter,adjacent_sum]

/-- Add the artificial cut at zero exactly when required to make the cut
set have odd cardinality. -/
def oddCutsOfWord {q : ℕ} (x : Word (q+1)) : Finset (Fin (q+1)) :=
  if jumps x%2=0 then insert 0 (internalCuts x) else internalCuts x

theorem oddCutsOfWord_succ {q : ℕ} (x : Word (q+1)) (i : Fin q) :
    i.succ ∈ oddCutsOfWord x ↔ x i.castSucc≠x i.succ := by
  unfold oddCutsOfWord
  split <;> simp [internalCuts_mem_succ]

theorem oddCutsOfWord_card {q : ℕ} (x : Word (q+1)) :
    (oddCutsOfWord x).card = (if jumps x%2=0 then jumps x+1 else jumps x) := by
  unfold oddCutsOfWord
  split <;> simp [internalCuts_card,card_insert_of_notMem,internalCuts_zero]

theorem wordOfCuts_oddCutsOfWord {q : ℕ} (x : Word (q+1)) (hx : x (Fin.last q)=0) :
    wordOfCuts (oddCutsOfWord x) = x := by
  apply word_eq_of_last_and_changes
  · exact (wordOfCuts_last _).trans hx.symm
  · intro i
    rw [wordOfCuts_change,oddCutsOfWord_succ]

theorem internalCuts_of_cuts {q : ℕ} (T : Finset (Fin (q+1))) :
    internalCuts (wordOfCuts T)=T.erase 0 := by
  ext i
  induction i using Fin.cases with
  | zero => simp [internalCuts_zero]
  | succ j => simp [internalCuts_mem_succ,wordOfCuts_change]

theorem oddCutsOfWord_wordOfCuts {q : ℕ} (T : Finset (Fin (q+1))) (hT : T.card%2=1) :
    oddCutsOfWord (wordOfCuts T) = T := by
  have hJ := internalCuts_card (wordOfCuts T)
  rw [internalCuts_of_cuts] at hJ
  by_cases hz : 0∈T
  · have hc := card_erase_add_one hz
    have hmod : jumps (wordOfCuts T)%2=0 := by omega
    rw [oddCutsOfWord,if_pos hmod,internalCuts_of_cuts,insert_erase hz]
  · have he : T.erase 0=T := erase_eq_of_notMem hz
    rw [he] at hJ
    have hmod : jumps (wordOfCuts T)%2≠0 := by omega
    rw [oddCutsOfWord,if_neg hmod,internalCuts_of_cuts,he]

theorem oddCuts_card_small {q : ℕ} (x : Word (q+1)) (hx : jumps x≤3) :
    (oddCutsOfWord x).card=1 ∨ (oddCutsOfWord x).card=3 := by
  rw [oddCutsOfWord_card]
  split <;> omega

theorem wordOfCuts_small {q : ℕ} (T : Finset (Fin (q+1))) (h : T.card=1 ∨ T.card=3) :
    jumps (wordOfCuts T)≤3 := by
  rw [← internalCuts_card,internalCuts_of_cuts]
  have he := card_erase_le (a := (0 : Fin (q+1))) (s := T)
  omega

/-- Binary words with at most three transitions and final zero are
equivalent to sets of one or three cut positions. -/
def smallCutEquiv (q : ℕ) :
    {T : Finset (Fin (q+1)) // T.card=1 ∨ T.card=3} ≃
      {x : Word (q+1) // jumps x≤3 ∧ x (Fin.last q)=0} where
  toFun T := ⟨wordOfCuts T.1,wordOfCuts_small T.1 T.2,wordOfCuts_last T.1⟩
  invFun x := ⟨oddCutsOfWord x.1,oddCuts_card_small x.1 x.2.1⟩
  left_inv T := Subtype.ext (oddCutsOfWord_wordOfCuts T.1 (by have := T.2; omega))
  right_inv x := Subtype.ext (wordOfCuts_oddCutsOfWord x.1 x.2.2)


end RunCounts.ThreeShell
end


section
-- CutShell
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts.ThreeShell

theorem wordOfCuts_singleton {q : ℕ} (a : Fin (q+1)) :
    wordOfCuts {a} = cutOne a.val := by
  apply word_eq_of_last_and_changes
  · rw [wordOfCuts_last]
    have ha := a.isLt
    have he : ¬q < a.val := by omega
    simp [cutOne,he]
  · intro i
    rw [wordOfCuts_change,mem_singleton]
    have hval : i.succ=a ↔ i.val+1=a.val := ⟨fun h=>congrArg Fin.val h,fun h => Fin.ext h⟩
    rw [hval]
    unfold cutOne
    simp only [Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> simp <;> omega

theorem wordOfCuts_triple {q : ℕ} {a b c : Fin (q+1)} (hab : a < b) (hbc : b < c) :
    wordOfCuts {a,b,c} = cutThree a.val b.val c.val := by
  apply word_eq_of_last_and_changes
  · rw [wordOfCuts_last]
    have ha := a.isLt
    have hc := c.isLt
    have h₁ : ¬q < a.val := by omega
    have h₂ : ¬q < c.val := by omega
    simp [cutThree,h₁,h₂]
  · intro i
    rw [wordOfCuts_change]
    have hval (x : Fin (q+1)) : i.succ=x ↔ i.val+1=x.val :=
      ⟨fun h=>congrArg Fin.val h,fun h => Fin.ext h⟩
    simp only [mem_insert,mem_singleton,hval,cutThree,Fin.val_castSucc,Fin.val_succ]
    change a.val < b.val at hab
    change b.val < c.val at hbc
    split_ifs <;> simp <;> omega

theorem wordOfCuts_singleton_any {n : ℕ} (a : Fin n) :
    wordOfCuts {a} = cutOne a.val := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ => exact wordOfCuts_singleton a

theorem wordOfCuts_triple_any {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    wordOfCuts {a,b,c} = cutThree a.val b.val c.val := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ => exact wordOfCuts_triple hab hbc

/-- The central shell of end-zero words can be counted by the short
cut sets that satisfy the central distance condition. -/
theorem central_last_zero_count_cuts (r : ℕ) (y : Word (2*r+2)) :
    (univ.filter (fun x : Word (2*r+2) =>
      jumps x≤3 ∧ hammingDist x y=r+1 ∧ x (Fin.last (2*r+1))=0)).card =
    (univ.filter (fun T : Finset (Fin (2*r+2)) =>
      (T.card=1 ∨ T.card=3) ∧ hammingDist (wordOfCuts T) y=r+1)).card := by
  classical
  symm
  apply le_antisymm
  · apply card_le_card_of_injOn (fun T => wordOfCuts T)
    · intro T hT
      obtain ⟨hc,hd⟩ := (mem_filter.mp hT).2
      exact mem_filter.mpr ⟨mem_univ _,wordOfCuts_small T hc,hd,wordOfCuts_last T⟩
    · intro T hT U hU hEq
      have ht := (mem_filter.mp hT).2.1
      have hu := (mem_filter.mp hU).2.1
      have he := oddCutsOfWord_wordOfCuts T (by omega)
      have hf := oddCutsOfWord_wordOfCuts U (by omega)
      change wordOfCuts T = wordOfCuts U at hEq
      rw [hEq] at he
      exact he.symm.trans hf
  · apply card_le_card_of_injOn (fun x => oddCutsOfWord x)
    · intro x hx
      obtain ⟨hj,hd,hz⟩ := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,oddCuts_card_small x hj,by rwa [wordOfCuts_oddCutsOfWord x hz]⟩
    · intro x hx z hz he
      have hx' := wordOfCuts_oddCutsOfWord x (mem_filter.mp hx).2.2.2
      have hz' := wordOfCuts_oddCutsOfWord z (mem_filter.mp hz).2.2.2
      change oddCutsOfWord x = oddCutsOfWord z at he
      rw [he] at hx'
      exact hx'.symm.trans hz'


end RunCounts.ThreeShell
end


section
-- CutFibers
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

/-- The block containing a cut, with adjacent positions grouped in pairs. -/
def cutBlock {m : ℕ} (t : Fin (2*m)) : Fin m :=
  ⟨t.val/2,by have := t.isLt; omega⟩

def blockCut {m : ℕ} (i : Fin m) (b : Bool) : Fin (2*m) :=
  ⟨2*i.val+(if b then 1 else 0),by have := i.isLt; split <;> omega⟩

@[simp] theorem cutBlock_blockCut {m : ℕ} (i : Fin m) (b : Bool) :
    cutBlock (blockCut i b)=i := by
  apply Fin.ext
  cases b <;> change (2*i.val+_) / 2=i.val <;> simp <;> omega

theorem blockCut_inj {m : ℕ} (i : Fin m) : Function.Injective (blockCut i) := by
  intro a b h
  have he := congrArg Fin.val h
  cases a <;> cases b <;> simp [blockCut] at * <;> omega

theorem blockCut_order {m : ℕ} {i j : Fin m} (h : i < j) (a b : Bool) :
    blockCut i a < blockCut j b := by
  change i.val < j.val at h
  change 2*i.val+(if a then 1 else 0) < 2*j.val+(if b then 1 else 0)
  split_ifs <;> omega

theorem cut_in_own_block {m : ℕ} (t : Fin (2*m)) : ∃ b, t=blockCut (cutBlock t) b := by
  refine ⟨decide (t.val%2=1),Fin.ext ?_⟩
  change t.val=2*(t.val/2)+(if decide (t.val%2=1) then 1 else 0)
  simp only [decide_eq_true_eq]
  split <;> omega

def centralCuts {m : ℕ} (y : Word (2*m)) : Finset (Finset (Fin (2*m))) :=
  univ.filter fun T => (T.card=1 ∨ T.card=3) ∧ hammingDist (wordOfCuts T) y=m

def blockSupport {m : ℕ} (T : Finset (Fin (2*m))) : Finset (Fin m) :=
  T.image cutBlock

def centralFiber {m : ℕ} (y : Word (2*m)) (S : Finset (Fin m)) :
    Finset (Finset (Fin (2*m))) := (centralCuts y).filter (fun T => blockSupport T=S)

private theorem support_singleton {m : ℕ} (t : Fin (2*m)) :
    blockSupport {t}={cutBlock t} := by simp [blockSupport]

theorem centralCuts_fiber_sum {m : ℕ} (y : Word (2*m)) :
    (centralCuts y).card =
      ∑ S ∈ ((univ : Finset (Fin m)).powersetCard 1 ∪
        (univ : Finset (Fin m)).powersetCard 2 ∪
        (univ : Finset (Fin m)).powersetCard 3), (centralFiber y S).card := by
  classical
  apply card_eq_sum_card_fiberwise
  intro T hT
  have ht := (mem_filter.mp hT).2.1
  have hle : (blockSupport T).card≤T.card := card_image_le
  have hpos : 0 < (blockSupport T).card := by
    obtain ⟨t,htmem⟩ := card_pos.mp (by omega : 0 < T.card)
    exact card_pos.mpr ⟨cutBlock t,mem_image_of_mem _ htmem⟩
  change blockSupport T ∈ ((univ : Finset (Fin m)).powersetCard 1 ∪
    univ.powersetCard 2 ∪ univ.powersetCard 3)
  simp only [mem_union,mem_powersetCard,subset_univ,true_and]
  omega

/-- A singleton support can only contain one cut, because one block
has two available positions and the allowed cut-set sizes are odd. -/
theorem centralFiber_single_cases {m : ℕ} (y : Word (2*m))
    (i : Fin m) (T : Finset (Fin (2*m))) :
    T∈centralFiber y {i} ↔ ∃ b : Bool,
      T={blockCut i b} ∧ 2*walkHeight y (blockCut i b).val=walkHeight y (2*m) := by
  classical
  constructor
  · intro hT
    obtain ⟨hC,hS⟩ := mem_filter.mp hT
    obtain ⟨hCard,hD⟩ := (mem_filter.mp hC).2
    have hsub : T⊆{blockCut i false,blockCut i true} := by
      intro t ht
      have hb : cutBlock t=i := by
        have he := mem_image_of_mem cutBlock ht
        change cutBlock t∈blockSupport T at he
        simpa [hS] using he
      obtain ⟨b,hr⟩ := cut_in_own_block t
      rw [hb] at hr
      rw [hr]
      cases b <;> simp
    have hTwo : T.card≤2 := (card_le_card hsub).trans card_le_two
    obtain ⟨t,rfl⟩ := card_eq_one.mp (by omega : T.card=1)
    have hb : cutBlock t=i := by simpa [support_singleton] using hS
    obtain ⟨b,hr⟩ := cut_in_own_block t
    rw [hb] at hr
    refine ⟨b,by rw [hr],?_⟩
    rw [wordOfCuts_singleton_any,hr] at hD
    exact (cutOne_central y _).mp hD
  · rintro ⟨b,rfl,he⟩
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,by simp [support_singleton]⟩
    · simp
    · rw [wordOfCuts_singleton_any]
      exact (cutOne_central y _).mpr he

theorem block_height_choice {m : ℕ} (y : Word (2*m)) (i : Fin m) (b : Bool) :
    2*walkHeight y (blockCut i b).val-walkHeight y (2*m) =
      blockMidpointTwice y i + if b then blockStep y i else -blockStep y i := by
  cases b <;> simp [blockCut,blockMidpointTwice,blockStep] <;> omega

theorem centralFiber_single_count {m : ℕ} (y : Word (2*m)) (i : Fin m) :
    (centralFiber y {i}).card=singleWeight (blockMidpointTwice y i) := by
  classical
  let B := univ.filter (fun b : Bool =>
    2*walkHeight y (blockCut i b).val=walkHeight y (2*m))
  let g (b : Bool) : Finset (Fin (2*m)) := {blockCut i b}
  have hi : Function.Injective g := fun _ _ h =>
    blockCut_inj i (singleton_inj.mp h)
  have himage : B.image g = centralFiber y {i} := by
    ext T
    simp only [B,g,mem_image,mem_filter,mem_univ,true_and,centralFiber_single_cases]
    constructor
    · rintro ⟨b,he,rfl⟩
      exact ⟨b,rfl,he⟩
    · rintro ⟨b,rfl,he⟩
      exact ⟨b,he,rfl⟩
  rw [←himage,card_image_of_injective _ hi]
  let u := blockMidpointTwice y i
  let e := blockStep y i
  have he : e=1 ∨ e= -1 := by
    obtain ⟨p,_,h⟩ := prefix_blocks_admissible y
    exact (h i).1
  have hx (b : Bool) : (2*walkHeight y (blockCut i b).val=walkHeight y (2*m)) ↔
      u+(if b then e else -e)=0 := by
    have h := block_height_choice y i b
    change _ = u+(if b then e else -e) at h
    omega
  simp only [B,card_filter,Fintype.univ_bool,sum_pair (by decide : true≠false),hx,if_true,
    Bool.false_eq_true,if_false,singleWeight,holdsAt]
  change (if u+e=0 then 1 else 0)+(if u-e=0 then 1 else 0)=
    (if u=2*0+1 ∨ u=2*0-1 then 1 else 0)
  split_ifs <;> omega


end RunCounts.ThreeShell
end


section
-- TripleFiber
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

private def orientedCut {m : ℕ} (y : Word (2*m)) (i : Fin m) (b : Bool) : Fin (2*m) :=
  blockCut i (if blockStep y i=1 then b else !b)

@[simp] private theorem cutBlock_orientedCut {m : ℕ} (y : Word (2*m)) (i : Fin m) (b : Bool) :
    cutBlock (orientedCut y i b)=i := cutBlock_blockCut _ _

private theorem orientedCut_inj {m : ℕ} (y : Word (2*m)) (i : Fin m) :
    Function.Injective (orientedCut y i) := by
  intro a b h
  have he := blockCut_inj i h
  split_ifs at he <;> simpa using he

private theorem orientedCut_surj {m : ℕ} (y : Word (2*m)) (t : Fin (2*m)) :
    ∃ b, t=orientedCut y (cutBlock t) b := by
  obtain ⟨b,hb⟩ := cut_in_own_block t
  by_cases h : blockStep y (cutBlock t)=1
  · exact ⟨b,by simpa [orientedCut,h] using hb⟩
  · exact ⟨!b,by simpa [orientedCut,h] using hb⟩

private theorem orientedCut_height {m : ℕ} (y : Word (2*m)) (i : Fin m) (b : Bool) :
    2*walkHeight y (orientedCut y i b).val-walkHeight y (2*m) =
      blockMidpointTwice y i + if b then 1 else -1 := by
  obtain ⟨p,_,hp⟩ := prefix_blocks_admissible y
  rcases (hp i).1 with he | he <;> cases b <;>
    simp [orientedCut,he,block_height_choice]

private theorem orientedCut_order {m : ℕ} (y : Word (2*m)) {i j : Fin m} (h : i < j)
    (a b : Bool) : orientedCut y i a < orientedCut y j b := blockCut_order h _ _

private theorem triple_height_iff {m : ℕ} (y : Word (2*m))
    {i j k : Fin m} (hij : i < j) (hjk : j < k) (a b c : Bool) :
    hammingDist (wordOfCuts {orientedCut y i a,orientedCut y j b,orientedCut y k c}) y=m ↔
      blockMidpointTwice y i - blockMidpointTwice y j + blockMidpointTwice y k +
        (if a then 1 else -1) - (if b then 1 else -1) + (if c then 1 else -1)=0 := by
  have h₁ := orientedCut_order y hij a b
  have h₂ := orientedCut_order y hjk b c
  rw [wordOfCuts_triple_any h₁ h₂,cutThree_central y (le_of_lt h₁) (le_of_lt h₂)]
  have hi := orientedCut_height y i a
  have hj := orientedCut_height y j b
  have hk := orientedCut_height y k c
  omega

/-- Exactly one cut is chosen in each of three occupied blocks. -/
theorem centralFiber_triple_count {m : ℕ} (y : Word (2*m)) {i j k : Fin m}
    (hij : i < j) (hjk : j < k) :
    (centralFiber y {i,j,k}).card =
      assignmentCount (blockMidpointTwice y i-blockMidpointTwice y j+blockMidpointTwice y k) := by
  classical
  let g (b : Bool × Bool × Bool) : Finset (Fin (2*m)) :=
    {orientedCut y i b.1,orientedCut y j b.2.1,orientedCut y k b.2.2}
  let B := univ.filter (fun b : Bool × Bool × Bool => hammingDist (wordOfCuts (g b)) y=m)
  have hik := hij.trans hjk
  have hcard (v : Bool × Bool × Bool) : (g v).card=3 := by
    apply card_triple_eq_three_iff.mpr
    exact ⟨ne_of_lt (orientedCut_order y hij _ _),ne_of_lt (orientedCut_order y hik _ _),
      ne_of_lt (orientedCut_order y hjk _ _)⟩
  have hsupport (v : Bool × Bool × Bool) : blockSupport (g v)={i,j,k} := by
    simp [g,blockSupport]
  have hgi : Function.Injective g := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    have ha : orientedCut y i a∈g (a',b',c') := h ▸ (by simp [g])
    have hb : orientedCut y j b∈g (a',b',c') := h ▸ (by simp [g])
    have hc : orientedCut y k c∈g (a',b',c') := h ▸ (by simp [g])
    have cross (l r : Fin m) (hn : l≠r) (v w : Bool) :
        orientedCut y l v ≠ orientedCut y r w := by
      intro he
      apply hn
      simpa using congrArg cutBlock he
    have ea : a=a' := orientedCut_inj y i (by
      simpa [g,cross i j (ne_of_lt hij),cross i k (ne_of_lt hik)] using ha)
    have eb : b=b' := orientedCut_inj y j (by
      simpa [g,cross j i (ne_of_gt hij),cross j k (ne_of_lt hjk)] using hb)
    have ec : c=c' := orientedCut_inj y k (by
      simpa [g,cross k i (ne_of_gt hik),cross k j (ne_of_gt hjk)] using hc)
    simp [ea,eb,ec]
  have himage : B.image g=centralFiber y {i,j,k} := by
    ext T
    constructor
    · rintro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr (hcard v),
        (mem_filter.mp hv).2⟩,hsupport v⟩
    · intro hT
      obtain ⟨hC,hS⟩ := mem_filter.mp hT
      obtain ⟨hCard,hD⟩ := (mem_filter.mp hC).2
      have hit (l : Fin m) (hl : l∈({i,j,k} : Finset (Fin m))) :
          ∃ b, orientedCut y l b∈T := by
        have hd : l∈blockSupport T := hS ▸ hl
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
        obtain ⟨b,he⟩ := orientedCut_surj y t
        exact ⟨b,he ▸ ht⟩
      obtain ⟨a,ha⟩ := hit i (by simp)
      obtain ⟨b,hb⟩ := hit j (by simp)
      obtain ⟨c,hc⟩ := hit k (by simp)
      have hsub : g (a,b,c)⊆T := by
        intro x hx
        simp [g] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      have hEq : g (a,b,c)=T := eq_of_subset_of_card_le hsub (by rw [hcard]; omega)
      refine mem_image.mpr ⟨(a,b,c),mem_filter.mpr ⟨mem_univ _,?_⟩,hEq⟩
      rwa [hEq]
  rw [←himage,card_image_of_injective _ hgi]
  rw [assignmentCount_eq_choices]
  congr 1
  ext v
  rcases v with ⟨a,b,c⟩
  simp only [B,g,mem_filter,mem_univ,true_and]
  exact triple_height_iff y hij hjk a b c


end RunCounts.ThreeShell
end


section
-- PairFiber
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

private def pairFull {m : ℕ} (i j : Fin m) : Finset (Fin (2*m)) :=
  {blockCut i false,blockCut i true,blockCut j false,blockCut j true}

private theorem pairFull_card {m : ℕ} {i j : Fin m} (hij : i < j) :
    (pairFull i j).card=4 := by
  have cross (a b : Bool) : blockCut i a ≠ blockCut j b := ne_of_lt (blockCut_order hij a b)
  have hi : blockCut i false ≠ blockCut i true := fun h=>by have := blockCut_inj i h; contradiction
  have hj : blockCut j false ≠ blockCut j true := fun h=>by have := blockCut_inj j h; contradiction
  unfold pairFull
  rw [card_insert_of_notMem (by simp [hi,cross]),card_insert_of_notMem (by simp [cross]),card_pair hj]

private def pairPattern {m : ℕ} (i j : Fin m) (b : Bool × Bool) : Finset (Fin (2*m)) :=
  if b.1 then {blockCut i false,blockCut i true,blockCut j b.2}
  else {blockCut i b.2,blockCut j false,blockCut j true}

private def missingCut {m : ℕ} (i j : Fin m) (b : Bool × Bool) : Fin (2*m) :=
  if b.1 then blockCut j (!b.2) else blockCut i (!b.2)

private theorem pattern_erase {m : ℕ} {i j : Fin m} (hij : i < j) (b : Bool × Bool) :
    pairPattern i j b = (pairFull i j).erase (missingCut i j b) := by
  have cross (a b : Bool) : blockCut i a ≠ blockCut j b := ne_of_lt (blockCut_order hij a b)
  have hi : blockCut i false ≠ blockCut i true := fun h=>by have := blockCut_inj i h; contradiction
  have hj : blockCut j false ≠ blockCut j true := fun h=>by have := blockCut_inj j h; contradiction
  rcases b with ⟨p,s⟩
  cases p <;> cases s <;> ext t <;>
    simp only [pairPattern,missingCut,pairFull,mem_insert,mem_singleton,mem_erase,
      Bool.not_true,Bool.not_false,if_false,if_true,Bool.false_eq_true] <;>
    grind

private theorem missingCut_mem {m : ℕ} (i j : Fin m) (b : Bool × Bool) :
    missingCut i j b∈pairFull i j := by
  rcases b with ⟨p,s⟩
  cases p <;> cases s <;> simp [missingCut,pairFull]

private theorem pattern_inj {m : ℕ} {i j : Fin m} (hij : i < j) :
    Function.Injective (pairPattern i j) := by
  intro a b h
  have he : missingCut i j a = missingCut i j b := by
    rw [pattern_erase hij,pattern_erase hij] at h
    by_contra hn
    have hm : missingCut i j a ∈ (pairFull i j).erase (missingCut i j b) :=
      mem_erase.mpr ⟨hn,missingCut_mem i j a⟩
    rw [←h] at hm
    exact notMem_erase _ _ hm
  rcases a with ⟨a,v⟩
  rcases b with ⟨b,w⟩
  cases a <;> cases b
  · simp only [missingCut,Bool.false_eq_true,if_false] at he
    simpa using blockCut_inj i he
  · simp only [missingCut,Bool.false_eq_true,if_false,if_true] at he
    exact (ne_of_lt (blockCut_order hij _ _) he).elim
  · simp only [missingCut,Bool.false_eq_true,if_false,if_true] at he
    exact (ne_of_lt (blockCut_order hij _ _) he.symm).elim
  · simp only [missingCut,if_true] at he
    simpa using blockCut_inj j he

private theorem missingCut_surj {m : ℕ} {i j : Fin m} {t : Fin (2*m)} (ht : t∈pairFull i j) :
    ∃ v : Bool × Bool, t=missingCut i j v := by
  simp only [pairFull,mem_insert,mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨(false,true),rfl⟩
  · exact ⟨(false,false),rfl⟩
  · exact ⟨(true,true),rfl⟩
  · exact ⟨(true,false),rfl⟩

private theorem pairPattern_support {m : ℕ} (i j : Fin m) (b : Bool × Bool) :
    blockSupport (pairPattern i j b) = {i,j} := by
  rcases b with ⟨p,s⟩
  cases p <;> ext l <;> simp [blockSupport,pairPattern]

private theorem pair_height_first {m : ℕ} (y : Word (2*m)) {i j : Fin m} (hij : i < j) (b : Bool) :
    hammingDist (wordOfCuts (pairPattern i j (true,b))) y=m ↔
      blockMidpointTwice y j+(if b then blockStep y j else -blockStep y j)=2*blockStep y i := by
  have hi : blockCut i false < blockCut i true := by change 2*i.val+0 < 2*i.val+1; omega
  have hj := blockCut_order hij true b
  have hc := block_height_choice y j b
  change hammingDist (wordOfCuts {blockCut i false,blockCut i true,blockCut j b}) y=m ↔ _
  rw [wordOfCuts_triple_any hi hj,cutThree_central y (le_of_lt hi) (le_of_lt hj)]
  unfold blockStep at *
  change 2*(walkHeight y (2*i.val+0)-walkHeight y (2*i.val+1)+walkHeight y (blockCut j b).val)=_ ↔ _
  simp only [Nat.add_zero]
  omega

private theorem pair_height_second {m : ℕ} (y : Word (2*m)) {i j : Fin m} (hij : i < j) (b : Bool) :
    hammingDist (wordOfCuts (pairPattern i j (false,b))) y=m ↔
      blockMidpointTwice y i+(if b then blockStep y i else -blockStep y i)= -2*blockStep y j := by
  have hi := blockCut_order hij b false
  have hj : blockCut j false < blockCut j true := by change 2*j.val+0 < 2*j.val+1; omega
  have hc := block_height_choice y i b
  change hammingDist (wordOfCuts {blockCut i b,blockCut j false,blockCut j true}) y=m ↔ _
  rw [wordOfCuts_triple_any hi hj,cutThree_central y (le_of_lt hi) (le_of_lt hj)]
  unfold blockStep at *
  change 2*(walkHeight y (blockCut i b).val-walkHeight y (2*j.val+0)+walkHeight y (2*j.val+1))=_ ↔ _
  simp only [Nat.add_zero]
  omega

private theorem pair_indicator (u e z : ℤ) (he : e=1 ∨ e= -1) :
    (if u+e=2*z then (1 : ℕ) else 0)+(if u+-e=2*z then 1 else 0) =
    if holdsAt u z then 1 else 0 := by
  unfold holdsAt
  have hp : u+1=2*z ↔ u=2*z-1 := by omega
  have hm : u+-1=2*z ↔ u=2*z+1 := by omega
  have hn : u+-(-1)=2*z ↔ u=2*z-1 := by omega
  rcases he with rfl | rfl <;>
    simp only [hp,hm,hn] <;>
    by_cases ha : u=2*z+1 <;> by_cases hb : u=2*z-1 <;> simp [ha,hb] <;> omega

theorem centralFiber_pair_count {m : ℕ} (y : Word (2*m)) {i j : Fin m} (hij : i < j) :
    (centralFiber y {i,j}).card =
      pairCount (blockMidpointTwice y i) (blockMidpointTwice y j) (blockStep y i) (blockStep y j) := by
  classical
  let B := univ.filter (fun b : Bool × Bool => hammingDist (wordOfCuts (pairPattern i j b)) y=m)
  have himage : B.image (pairPattern i j)=centralFiber y {i,j} := by
    ext T
    constructor
    · rintro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have hc : (pairPattern i j b).card=3 := by
        have he := card_erase_add_one (missingCut_mem i j b)
        rw [pairFull_card hij] at he
        rw [pattern_erase hij]
        omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr hc,(mem_filter.mp hb).2⟩,
        pairPattern_support i j b⟩
    · intro hT
      obtain ⟨hC,hS⟩ := mem_filter.mp hT
      obtain ⟨hCard,hD⟩ := (mem_filter.mp hC).2
      have ht₃ : T.card=3 := by
        have hle : (blockSupport T).card≤T.card := card_image_le
        rw [hS,card_pair (ne_of_lt hij)] at hle
        omega
      have hsub : T⊆pairFull i j := by
        intro t ht
        have hb : cutBlock t∈({i,j} : Finset (Fin m)) := hS ▸ (mem_image_of_mem _ ht)
        obtain ⟨b,he⟩ := cut_in_own_block t
        rw [he]
        simp only [mem_insert,mem_singleton] at hb
        rcases hb with hb | hb <;> rw [hb] <;> cases b <;> simp [pairFull]
      have hDiff : ((pairFull i j) \ T).card=1 := by
        rw [card_sdiff_of_subset hsub,pairFull_card hij,ht₃]
      obtain ⟨t,ht⟩ := card_eq_one.mp hDiff
      have hmem : t∈(pairFull i j) \ T := ht ▸ mem_singleton_self t
      obtain ⟨htU,htT⟩ := mem_sdiff.mp hmem
      have hEq : (pairFull i j).erase t=T := by
        symm
        apply eq_of_subset_of_card_le
        · intro a ha
          exact mem_erase.mpr ⟨fun h=>htT (h ▸ ha),hsub ha⟩
        · have he := card_erase_add_one htU
          rw [pairFull_card hij] at he
          omega
      obtain ⟨v,hv⟩ := missingCut_surj htU
      have he : pairPattern i j v=T := by rw [pattern_erase hij,←hv,hEq]
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩,he⟩
  rw [←himage,card_image_of_injective _ (pattern_inj hij)]
  obtain ⟨p,_,hp⟩ := prefix_blocks_admissible y
  have hi := (hp i).1
  have hj := (hp j).1
  simp only [B,card_filter,Fintype.sum_prod_type,Fintype.univ_bool,sum_pair (by decide : true≠false),
    pair_height_first y hij,pair_height_second y hij,Bool.false_eq_true,if_false,if_true,
    pairCount]
  rw [pair_indicator _ _ _ hj,show -2*blockStep y j=2*(-blockStep y j) by ring,
    pair_indicator _ _ _ hi]


end RunCounts.ThreeShell
end


section
-- NearMiddle
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

private def weightedCuts {m : ℕ} (y : Word (2*m)) : ℕ :=
    (∑ i : Fin m, singleWeight (blockMidpointTwice y i)) +
      (∑ s ∈ (univ : Finset (Fin m)).powersetCard 2,
        pairWeight (blockMidpointTwice y) (blockStep y) s) +
      (∑ s ∈ (univ : Finset (Fin m)).powersetCard 3,
        tripleWeight (blockMidpointTwice y) s)

private theorem centralCuts_eq_weighted {m : ℕ} (y : Word (2*m)) :
    (centralCuts y).card=weightedCuts y := by
  classical
  let U : Finset (Fin m) := univ
  have h₁₂ : Disjoint (U.powersetCard 1) (U.powersetCard 2) :=
    U.pairwise_disjoint_powersetCard (by decide)
  have h₁₃ : Disjoint (U.powersetCard 1) (U.powersetCard 3) :=
    U.pairwise_disjoint_powersetCard (by decide)
  have h₂₃ : Disjoint (U.powersetCard 2) (U.powersetCard 3) :=
    U.pairwise_disjoint_powersetCard (by decide)
  unfold weightedCuts
  rw [centralCuts_fiber_sum,sum_union (disjoint_union_left.mpr ⟨h₁₃,h₂₃⟩),sum_union h₁₂]
  have h1 : (∑ S ∈ U.powersetCard 1, (centralFiber y S).card) =
      ∑ i, singleWeight (blockMidpointTwice y i) := by
    rw [powersetCard_one,sum_map]
    exact sum_congr rfl (fun i _ => centralFiber_single_count y i)
  have h2 : (∑ S ∈ U.powersetCard 2, (centralFiber y S).card) =
      ∑ S ∈ U.powersetCard 2, pairWeight (blockMidpointTwice y) (blockStep y) S := by
    apply sum_congr rfl
    intro S hs
    have hlen : S.sort.length=2 := (length_sort _).trans (mem_powersetCard.mp hs).2
    obtain ⟨i,j,h⟩ := List.length_eq_two.mp hlen
    have ho := S.sortedLT_sort
    rw [h] at ho
    have hij : i < j := (List.pairwise_cons.mp ho.pairwise).1 _ (by simp)
    have he : S={i,j} := by ext x; rw [←mem_sort (· ≤ ·),h]; simp
    simp only [pairWeight,h]
    rw [he]
    exact centralFiber_pair_count y hij
  have h3 : (∑ S ∈ U.powersetCard 3, (centralFiber y S).card) =
      ∑ S ∈ U.powersetCard 3, tripleWeight (blockMidpointTwice y) S := by
    apply sum_congr rfl
    intro S hs
    have hlen : S.sort.length=3 := (length_sort _).trans (mem_powersetCard.mp hs).2
    obtain ⟨i,j,k,h⟩ := List.length_eq_three.mp hlen
    have ho := S.sortedLT_sort
    rw [h] at ho
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho.pairwise
    have hij : i < j := ha _ (by simp)
    have hjk : j < k := (List.pairwise_cons.mp hb).1 _ (by simp)
    have he : S={i,j,k} := by ext x; rw [←mem_sort (· ≤ ·),h]; simp
    simp only [tripleWeight,h]
    rw [he]
    exact centralFiber_triple_count y hij hjk
  rw [h1,h2,h3]

private theorem centralCuts_alternating {m : ℕ} :
    (centralCuts (alternatingToggle (fun _ : Fin (2*m) => 1))).card =
        m + m.choose 2 + 3*m.choose 3 := by
  rw [centralCuts_eq_weighted]
  unfold weightedCuts
  have hu : blockMidpointTwice (alternatingToggle (fun _ : Fin (2*m) => 1)) =
      (fun _ : Fin m => 1) := funext (fun i => (prefix_blocks_alternating i).1)
  have he : blockStep (alternatingToggle (fun _ : Fin (2*m) => 1)) =
      (fun _ : Fin m => 1) := funext (fun i => (prefix_blocks_alternating i).2)
  rw [hu,he]
  simpa only [Fintype.card_fin] using (alternating_block_count (α:=Fin m))

private theorem centralShell_card_cuts (r : ℕ) (y : Word (2*r+2)) :
    (univ.filter (fun x : Word (2*r+2) =>
      jumps x≤3 ∧ hammingDist x y=r+1)).card =
      2*(centralCuts (m:=r+1) y).card := by
  rw [central_shell_twice_last_zero r 3 y,central_last_zero_count_cuts]
  rfl

/-- Among centers of an even-dimensional cube the alternating center
maximizes the number of central-shell words with at most three jumps. -/
theorem centralShell_three_max (r : ℕ) (y : Word (2*r+2)) :
    (univ.filter (fun x : Word (2*r+2) =>
      jumps x≤3 ∧ hammingDist x y=r+1)).card ≤
    (univ.filter (fun x : Word (2*r+2) =>
      jumps x≤3 ∧ hammingDist x (alternatingToggle (fun _=>1))=r+1)).card := by
  let a : Word (2*(r+1)) := alternatingToggle (fun _ => 1)
  let B := (r+1)+(r+1).choose 2+3*(r+1).choose 3
  have hA : (centralCuts a).card=B := centralCuts_alternating (m:=r+1)
  have hY : (centralCuts (m:=r+1) y).card≤B := by
    rw [centralCuts_eq_weighted]
    exact prefix_consecutive_block_bound (m:=r+1) y
  calc
    _ = 2*(centralCuts (m:=r+1) y).card := centralShell_card_cuts r y
    _ ≤ 2*B := Nat.mul_le_mul_left 2 hY
    _ = 2*(centralCuts a).card := congrArg (2*·) hA.symm
    _ = _ := (centralShell_card_cuts r a).symm

theorem centralShell_three_alternating_count (r : ℕ) :
    (univ.filter (fun x : Word (2*r+2) =>
      jumps x≤3 ∧ hammingDist x (alternatingToggle (fun _=>1))=r+1)).card =
        2*((r+1)+(r+1).choose 2+3*(r+1).choose 3) :=
  (centralShell_card_cuts r _).trans (congrArg (2*·) (centralCuts_alternating (m:=r+1)))

/-- The original Hamming-ball volume inequality on the even near-middle
line with cutoff three below the full even threshold. -/
theorem volume_near_middle_three (d : ℕ) (hd : 2≤d) (y : Word (2*d+2)) :
    volume (2*d+2) (2*d-3) d y ≤ volume (2*d+2) (2*d-3) d (fun _=>1) :=
  (cutoff_three_central_shell_iff d hd y).mpr (centralShell_three_max d (alternatingToggle y))


end RunCounts.ThreeShell
end


section
-- DeletionLocal
namespace RunCounts.Deletion

def edge (a b : Bool) : ℕ := if a=b then 0 else 1

def exteriorEdge (a b : Option Bool) : ℕ :=
  match a,b with
  | some u,some v => edge u v
  | _,_ => 0

def oneDelta (a b : Option Bool) (z : Bool) : ℕ :=
  exteriorEdge a (some z) + exteriorEdge (some z) b - exteriorEdge a b

def twoDelta (a b : Option Bool) (u v : Bool) : ℕ :=
  exteriorEdge a (some u) + edge u v + exteriorEdge (some v) b - exteriorEdge a b

def oneJump (a b : Option Bool) (z : Bool) (j : ℕ) : ℕ := j+oneDelta a b z

def twoJump (a b : Option Bool) (u v : Bool) (j : ℕ) : ℕ := j+twoDelta a b u v

def indicator (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

def oneCount (a b : Option Bool) (j e k d : ℕ) : ℕ :=
  indicator (e≤d ∧ k<oneJump a b false j) +
    indicator (e+1≤d ∧ k<oneJump a b true j)

def twoCount (a b : Option Bool) (j e k d : ℕ) : ℕ :=
  indicator (e≤d ∧ k<twoJump a b false false j) +
    indicator (e+1≤d ∧ k<twoJump a b false true j) +
    indicator (e+1≤d ∧ k<twoJump a b true false j) +
    indicator (e+2≤d ∧ k<twoJump a b true true j)

def lowResidual (a b : Option Bool) (j e k d : ℕ) : ℕ :=
  indicator (e+2≤d ∧ k<oneJump a b true j)

def boundaryResidual (a b : Option Bool) (j e k d : ℕ) : ℕ :=
  indicator (e+1≤d ∧
    ((a=some true ∧ b=some true ∧ k<j+2 ∧ j≤k) ∨
      (((a=none ∧ b=some true) ∨ (a=some true ∧ b=none)) ∧ j=k)))

private theorem oneDelta_bounded : ∀ a b z, oneDelta a b z≤2 := by decide

private theorem twoDelta_bounded : ∀ a b u v, twoDelta a b u v≤2 := by decide

private def boundaryType (a b : Option Bool) (h : ℕ) : Prop :=
  (a=some true ∧ b=some true ∧ h≤2 ∧ 0<h) ∨
    (((a=none ∧ b=some true) ∨ (a=some true ∧ b=none)) ∧ h=1)

private instance (a b : Option Bool) (h : ℕ) : Decidable (boundaryType a b h) := by
  unfold boundaryType
  infer_instance

private def score (h g δ e : ℕ) : ℕ := indicator (e<g ∧ h≤δ)

set_option maxRecDepth 10000 in
private theorem finite_table :
    ∀ (a b : Option Bool) (h g : Fin 4), (a≠none ∨ b≠none) →
    score h g (twoDelta a b false false) 0 + score h g (twoDelta a b false true) 1 +
      score h g (twoDelta a b true false) 1 + score h g (twoDelta a b true true) 2 =
    (score h g (oneDelta a b false) 0 + score h g (oneDelta a b true) 1) +
      indicator (1<g.val ∧ h.val≤2) + score h g (oneDelta a b true) 2 +
      indicator (1<g.val ∧ boundaryType a b h) := by
  decide

/-- For a center pair 00 this accounts for every way of inserting two
bits, for a fixed exterior word. By bit complementation the same
calculation applies to a center pair 11. -/
theorem deletion_exact_local (a b : Option Bool) (j e k d : ℕ)
    (hk : 2≤k) (hb : a≠none ∨ b≠none) :
    twoCount a b j e k d =
      oneCount a b j e k d + indicator (e+1≤d ∧ k-2<j) +
      lowResidual a b j e k d + boundaryResidual a b j e k d := by
  let h : Fin 4 := ⟨min 3 (k+1-j), by omega⟩
  let g : Fin 4 := ⟨min 3 (d+1-e), by omega⟩
  have hj (δ : ℕ) (hd : δ≤2) : (k<j+δ) ↔ h.val≤δ := by
    simp only [h]
    omega
  have he (δ : ℕ) (hd : δ≤2) : (e+δ≤d) ↔ δ<g.val := by
    simp only [g]
    omega
  have hj0 : j≤k ↔ 0<h.val := by simp only [h]; omega
  have hj1 : j=k ↔ h.val=1 := by simp only [h]; omega
  have hj2 : k-2<j ↔ h.val≤2 := by simp only [h]; omega
  have he0 : e≤d ↔ 0<g.val := by simpa using he 0 (by decide)
  have H := finite_table a b h g hb
  unfold score boundaryType at H
  unfold twoCount oneCount lowResidual boundaryResidual oneJump twoJump
  simp only [he0,he 1 (by decide),he 2 (by decide),hj _ (oneDelta_bounded _ _ _),
    hj _ (twoDelta_bounded _ _ _ _),hj 2 (by decide),hj0,hj1,hj2]
  exact H


end RunCounts.Deletion
end


section
-- DiagonalInduction
open Finset OMA.S_mo_491521

namespace RunCounts.Deletion

def outsideBall (n k d : ℕ) (y : Word n) : ℕ :=
  (univ.filter (fun x : Word n => hammingDist x y≤d ∧ k<jumps x)).card

private def ballSize (n d : ℕ) (y : Word n) : ℕ :=
  (univ.filter (fun x : Word n => hammingDist x y≤d)).card

private theorem constant_ballSize {n d : ℕ} (y : Word n) :
    ballSize n d y=ballSize n d (fun _=>1) := by
  have twice (a b : Fin 2) : (a+b)+b=a := by fin_cases a <;> fin_cases b <;> decide
  let F : Word n ≃ Word n :=
    ⟨fun w i => w i+(y i+1),fun w i => w i+(y i+1),
      by intro w; funext i; exact twice _ _,
      by intro w; funext i; exact twice _ _⟩
  have hY : F y=(fun _=>1) := by
    funext i
    change y i+(y i+1)=1
    generalize y i=b
    fin_cases b <;> decide
  have hD (w : Word n) : hammingDist (F w) (F y)=hammingDist w y :=
    hammingDist_comp (fun i b => b+(y i+1)) (fun _ _ _ h => add_right_cancel h)
  unfold ballSize
  apply card_equiv F
  intro w
  simp only [mem_filter,mem_univ,true_and,←hY,hD]

private theorem volume_add_outside_eq_ball {n k d : ℕ} (y : Word n) :
    volume n k d y + outsideBall n k d y = ballSize n d y := by
  let B := univ.filter (fun x : Word n => hammingDist x y≤d)
  have he₁ : B.filter (fun x => jumps x≤k) =
      univ.filter (fun x => jumps x≤k ∧ hammingDist x y≤d) := by
    ext x
    simp [B,and_comm]
  have he₂ : B.filter (fun x => ¬jumps x≤k) =
      univ.filter (fun x => hammingDist x y≤d ∧ k<jumps x) := by
    ext x
    simp [B,not_le]
  unfold volume outsideBall ballSize
  rw [←he₁,←he₂]
  exact card_filter_add_card_filter_not (s:=B) _

theorem volume_le_iff_outside_ge {n k d : ℕ} (y : Word n) :
    volume n k d y≤volume n k d (fun _=>1) ↔
      outsideBall n k d (fun _=>1)≤outsideBall n k d y := by
  have hy := volume_add_outside_eq_ball (k:=k) (d:=d) y
  have hc := volume_add_outside_eq_ball (k:=k) (d:=d) (fun _=>1 : Word n)
  rw [constant_ballSize] at hy
  omega

def HasFlat {n : ℕ} (y : Word n) : Prop :=
  ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j

/-- The exact remaining inputs for the entire k=2d-3 diagonal.
The deletion premise compares residuals at the same lengths, with all
counts kept in natural numbers. -/
theorem three_below_diagonal_of_deletion
    (alternating : ∀ n d, 3≤d → 2*d+2<n → ∀ y : Word n, ¬HasFlat y →
      outsideBall n (2*d-3) d (fun _=>1)≤outsideBall n (2*d-3) d y)
    (step : ∀ n d, 3≤d → 2*d+2<n → ∀ y : Word n, HasFlat y →
      ∃ y₁ : Word (n-1), ∃ y₂ : Word (n-2),
        outsideBall (n-1) (2*d-3) d y₁ +
          outsideBall (n-2) (2*(d-1)-3) (d-1) y₂ +
          outsideBall n (2*d-3) d (fun _=>1) ≤
        outsideBall n (2*d-3) d y +
          outsideBall (n-1) (2*d-3) d (fun _=>1) +
          outsideBall (n-2) (2*(d-1)-3) (d-1) (fun _=>1)) :
    ∀ n d, 2≤d → 2*d<n → ∀ y : Word n,
      volume n (2*d-3) d y≤volume n (2*d-3) d (fun _=>1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hd hn y
    by_cases h2 : d=2
    · subst d
      exact volume_cutoff_one n 2 y hn
    have h3 : 3≤d := by omega
    by_cases hm : n=2*d+1
    · subst n
      exact (volume_at_odd_half (2*d-3) d y (fun _=>1)).le
    by_cases he : n=2*d+2
    · subst n
      exact ThreeShell.volume_near_middle_three d hd y
    have hN : 2*d+2<n := by omega
    apply (volume_le_iff_outside_ge y).mpr
    by_cases hf : HasFlat y
    · obtain ⟨y₁,y₂,hs⟩ := step n d h3 hN y hf
      have hi1 := (volume_le_iff_outside_ge y₁).mp (ih (n-1) (by omega) d hd (by omega) y₁)
      have hi2 := (volume_le_iff_outside_ge y₂).mp
        (ih (n-2) (by omega) (d-1) (by omega) (by omega) y₂)
      omega
    · exact alternating n d h3 hN y hf


end RunCounts.Deletion
end


section
-- AlternatingComparison
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts

private def flipBits (n : ℕ) : Word n ≃ Word n where
  toFun x i := x i + 1
  invFun x i := x i + 1
  left_inv x := by
    funext i
    change (x i + 1) + 1 = x i
    generalize x i = b
    fin_cases b <;> decide
  right_inv x := by
    funext i
    change (x i + 1) + 1 = x i
    generalize x i = b
    fin_cases b <;> decide

private theorem flipBits_dist {n : ℕ} (x y : Word n) :
    hammingDist (flipBits n x) (flipBits n y) = hammingDist x y :=
  hammingDist_comp (fun _ b => b+1) (fun _ _ _ h => add_right_cancel h)

private theorem volume_flipBits {m k d : ℕ} (y : Word (m+1)) :
    volume (m+1) k d (flipBits (m+1) y) = volume (m+1) k d y := by
  unfold volume
  symm
  apply card_equiv (flipBits (m+1))
  intro x
  have hJ : jumps (flipBits (m+1) x) = jumps x := jumps_complement x
  simp [hJ,flipBits_dist]

private theorem jumpBall_at_most_half (m d j : ℕ) (hd : 2*d < m+1) :
    2 * (jumpBall m d j).card ≤ (jumpClass m j).card := by
  classical
  let T := jumpClass m j
  let A := jumpBall m d j
  let B := T.filter fun x => m+1-d ≤ hammingDist x (fun _ => 0)
  have hc : A.card = B.card := by
    apply card_equiv (flipBits (m+1))
    intro x
    have h0 : flipBits (m+1) (fun _ => 1) = (fun _ => 0) := by
      funext i
      change (1 : Fin 2) + 1 = 0
      decide
    have he := flipBits_dist x (fun _ => 1)
    rw [h0] at he
    have hj : jumps (flipBits (m+1) x) = jumps x := jumps_complement x
    have hs := distances_add x
    simp only [A,B,T,jumpBall,jumpClass,mem_filter,mem_univ,true_and,he,hj]
    omega
  have hdj : Disjoint A B := disjoint_left.mpr fun x hx hy => by
    simp only [A,B,T,jumpBall,jumpClass,mem_filter,mem_univ,true_and] at hx hy
    omega
  have hu : A ∪ B ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have hr := card_le_card hu
  rw [card_union_of_disjoint hdj, ← hc] at hr
  change 2 * A.card ≤ T.card
  omega

private theorem eq_const_of_jumps_zero {m : ℕ} (x : Word (m+1)) (hx : jumps x = 0) :
    x = fun _ => x 0 := by
  classical
  have hstep (i : Fin m) : x i.castSucc = x i.succ := by
    have h : (if x i.castSucc ≠ x i.succ then (1:ℕ) else 0) ≤ jumps x := by
      rw [adjacent_sum]
      exact single_le_sum (f := fun j : Fin m => if x j.castSucc ≠ x j.succ then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    by_contra hn
    simp [hn,hx] at h
  have h (l : ℕ) (hl : l < m+1) : x ⟨l,hl⟩ = x 0 := by
    induction l with
    | zero => rfl
    | succ l ih =>
      exact (hstep ⟨l,by omega⟩).symm.trans (ih (by omega))
  exact funext fun i => h i.val i.isLt

theorem jumpClass_zero_le_two (m : ℕ) : (jumpClass m 0).card ≤ 2 := by
  have hc : (jumpClass m 0).card ≤ (univ : Finset (Fin 2)).card := by
    apply card_le_card_of_injOn (fun x : Word (m+1) => x 0) (by simp [Set.MapsTo])
    intro x hx y hy h
    have hx0 : jumps x = 0 := (mem_filter.mp hx).2
    have hy0 : jumps y = 0 := (mem_filter.mp hy).2
    rw [eq_const_of_jumps_zero x hx0, eq_const_of_jumps_zero y hy0]
    exact funext fun _ => h
  simpa using hc

private theorem jumpClass_reverse (m j : ℕ) (hj : j ≤ m) :
    (jumpClass m j).card = (jumpClass m (m-j)).card := by
  apply card_equiv (alternatingToggleEquiv (m+1))
  intro x
  change x ∈ jumpClass m j ↔ alternatingToggle x ∈ jumpClass m (m-j)
  simp only [jumpClass,mem_filter,mem_univ,true_and]
  have h := alternatingToggle_jumps x
  omega

theorem jumpBall_reverse_le (m d j : ℕ) (hd : 2*d < m+1) (hj : 2*j ≤ m) :
    (jumpBall m d (m-j)).card ≤ (jumpBall m d j).card := by
  have hclass := jumpClass_reverse m j (by omega)
  by_cases hz : j = 0
  · subst j
    simp only [Nat.sub_zero] at hclass ⊢
    have hm := jumpBall_at_most_half m d m hd
    have h0 := jumpClass_zero_le_two m
    have hp : 0 < (jumpBall m d 0).card := card_pos.mpr ⟨fun _ => 0, by
      simp [jumpBall,jumpClass,adjacent_sum]⟩
    omega
  · have h := jumpBall_normalized_mono m d j (m-j) hd (by omega) (by omega) (by omega)
    rw [← hclass] at h
    by_cases h0 : (jumpClass m j).card = 0
    · have hz' := card_le_card (filter_subset (fun x : Word (m+1) =>
          hammingDist x (fun _ => 0) ≤ d) (jumpClass m (m-j)))
      change (jumpBall m d (m-j)).card ≤ _ at hz'
      omega
    · exact Nat.le_of_mul_le_mul_right h (by omega)

private theorem sum_jumpBalls (m d : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, (jumpBall m d j).card =
      (univ.filter fun x : Word (m+1) => jumps x ∈ s ∧
        hammingDist x (fun _ => 0) ≤ d).card := by
  classical
  let B := univ.filter fun x : Word (m+1) => hammingDist x (fun _ => 0) ≤ d
  calc
    _ = ∑ j ∈ s, (B.filter fun x => jumps x = j).card := by
      apply sum_congr rfl
      intro j _
      congr 1
      ext x
      simp [B,jumpBall,jumpClass,and_comm]
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      ext x
      simp [B,and_comm]

private theorem reflected_mass_le (m k d : ℕ) (hk : k ≤ m) (hd : 2*d < m+1) :
    ∑ j ∈ Icc (m-k) m, (jumpBall m d j).card ≤
      ∑ j ∈ range (k+1), (jumpBall m d j).card := by
  let U := Icc (m-k) m
  let L := range (k+1)
  let f := fun j => (jumpBall m d j).card
  have he : ∑ j ∈ U \ L, f j = ∑ j ∈ L \ U, f (m-j) := by
    apply sum_bij (fun (j : ℕ) _ => m-j)
    · intro a ha
      simp only [U,L,mem_sdiff,mem_Icc,mem_range] at ha ⊢
      omega
    · intro a ha b hb hab
      simp only [U,L,mem_sdiff,mem_Icc,mem_range] at ha hb
      omega
    · intro a ha
      simp only [U,L,mem_sdiff,mem_Icc,mem_range] at ha
      refine ⟨m-a, ?_, by omega⟩
      simp only [U,L,mem_sdiff,mem_Icc,mem_range]
      omega
    · intro a ha
      simp only [U,L,mem_sdiff,mem_Icc,mem_range] at ha
      rw [show m-(m-a) = a by omega]
  have hle : ∑ j ∈ L \ U, f (m-j) ≤ ∑ j ∈ L \ U, f j := by
    apply sum_le_sum
    intro a ha
    simp only [U,L,mem_sdiff,mem_Icc,mem_range] at ha
    exact jumpBall_reverse_le m d a hd (by omega)
  have hu : U \ (U ∩ L) = U \ L := by ext a; simp
  have hl : L \ (U ∩ L) = L \ U := by ext a; simp
  change ∑ j ∈ U, f j ≤ ∑ j ∈ L, f j
  rw [← sum_sdiff (inter_subset_left : U ∩ L ⊆ U), ← sum_sdiff (inter_subset_right : U ∩ L ⊆ L),
    hu, hl, he]
  exact Nat.add_le_add_right hle _

theorem volume_alternating_zero (m k d : ℕ) (hk : k ≤ m) (hd : 2*d < m+1) :
    volume (m+1) k d (alternatingToggle (fun _ => 0)) ≤
      volume (m+1) k d (fun _ => 0) := by
  have hLow : (∑ j ∈ range (k+1), (jumpBall m d j).card) =
      volume (m+1) k d (fun _ => 0) := by
    rw [sum_jumpBalls,volume]
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_range]
    omega
  have hHigh : (∑ j ∈ Icc (m-k) m, (jumpBall m d j).card) =
      volume (m+1) k d (alternatingToggle (fun _ => 0)) := by
    rw [sum_jumpBalls,volume]
    apply card_equiv (alternatingToggleEquiv (m+1))
    intro x
    change _ ↔ alternatingToggle x ∈ _
    simp only [mem_filter,mem_univ,true_and,mem_Icc,alternatingToggle_dist]
    have hj := alternatingToggle_jumps x
    omega
  rw [← hLow, ← hHigh]
  exact reflected_mass_le m k d hk hd

/-- Every alternating binary center satisfies the original volume comparison,
for the full range of parameters. -/
theorem volume_of_no_flat (n k d : ℕ) (y : Word n) (hk : k ≤ n-1) (hd : 2*d<n)
    (hy : ¬ Deletion.HasFlat y) :
    volume n k d y ≤ volume n k d (fun _ => 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have hJ : jumps y = m := by
      rw [adjacent_sum]
      have hne (i : Fin m) : y i.castSucc ≠ y i.succ :=
        fun h => hy ⟨i.castSucc, i.succ, rfl, h⟩
      simp [hne]
    have h0 : jumps (alternatingToggle y) = 0 := by
      have h := alternatingToggle_jumps y
      omega
    have hc := eq_const_of_jumps_zero (alternatingToggle y) h0
    let b := alternatingToggle y 0
    change alternatingToggle y = (fun _ => b) at hc
    have hrep : y = alternatingToggle (fun _ => b) := by
      apply (alternatingToggleEquiv (m+1)).injective
      change alternatingToggle y = (alternatingToggleEquiv (m+1)).symm
        (alternatingToggleEquiv (m+1) (fun _ => b))
      simpa only [Equiv.symm_apply_apply] using hc
    have hflip : flipBits (m+1) (fun _ => 0) = (fun _ => 1) := by
      funext i
      change (0 : Fin 2) + 1 = 1
      decide
    have hAltFlip : flipBits (m+1) (alternatingToggle (fun _ => 0)) =
        alternatingToggle (fun _ => 1) := by
      funext i
      change ((0 : Fin 2) + ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) + 1 =
        1 + ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
      rw [zero_add, add_comm]
    have h := volume_alternating_zero m k d hk hd
    have huv := volume_flipBits (m:=m) (k:=k) (d:=d) (fun _ => 0)
    have hav := volume_flipBits (m:=m) (k:=k) (d:=d) (alternatingToggle (fun _ => 0))
    rw [hflip] at huv
    rw [hAltFlip] at hav
    rw [hrep, huv]
    have hb : b = 0 ∨ b = 1 := by
      generalize b = c
      fin_cases c <;> decide
    rcases hb with he|he
    · rw [he]
      exact h
    · rw [he,hav]
      exact h

theorem diagonal_from_flat_deletion
    (step : ∀ n d, 3≤d → 2*d+2<n → ∀ y : Word n, Deletion.HasFlat y →
      ∃ y₁ : Word (n-1), ∃ y₂ : Word (n-2),
        Deletion.outsideBall (n-1) (2*d-3) d y₁ +
          Deletion.outsideBall (n-2) (2*(d-1)-3) (d-1) y₂ +
          Deletion.outsideBall n (2*d-3) d (fun _=>1) ≤
        Deletion.outsideBall n (2*d-3) d y +
          Deletion.outsideBall (n-1) (2*d-3) d (fun _=>1) +
          Deletion.outsideBall (n-2) (2*(d-1)-3) (d-1) (fun _=>1)) :
    ∀ n d, 2≤d → 2*d<n → ∀ y : Word n,
      volume n (2*d-3) d y≤volume n (2*d-3) d (fun _=>1) := by
  apply Deletion.three_below_diagonal_of_deletion _ step
  intro n d h3 hn y hy
  exact (Deletion.volume_le_iff_outside_ge y).mp
    (volume_of_no_flat n (2*d-3) d y (by omega) (by omega) hy)


end RunCounts
end


section
-- EndpointDeletion
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts.Deletion

def bit (b : Bool) : Fin 2 := if b then 1 else 0

def isOne (b : Fin 2) : Bool := decide (b=1)

private theorem bit_isOne (b : Fin 2) : bit (isOne b)=b := by fin_cases b <;> decide

private theorem isOne_bit (b : Bool) : isOne (bit b)=b := by cases b <;> decide

def oneBit (b : Bool) : Word 1 := fun _ => bit b

def twoBits (a b : Bool) : Word 2 := Fin.cases (bit a) (fun _ => bit b)

def oneEquiv : Bool ≃ Word 1 where
  toFun := oneBit
  invFun x := isOne (x 0)
  left_inv a := isOne_bit a
  right_inv x := by
    funext i
    rw [Fin.eq_zero i]
    exact bit_isOne _

def twoEquiv : Bool × Bool ≃ Word 2 where
  toFun ab := twoBits ab.1 ab.2
  invFun x := (isOne (x 0),isOne (x 1))
  left_inv := by
    rintro ⟨a,b⟩
    exact Prod.ext (isOne_bit a) (isOne_bit b)
  right_inv x := by
    funext i
    fin_cases i
    · exact bit_isOne _
    · exact bit_isOne _

def appendChoice (p q : ℕ) : Word p × Word q ≃ Word (p+q) where
  toFun ab := Fin.append ab.1 ab.2
  invFun x := (fun i => x (i.castAdd q), fun i => x (i.natAdd p))
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv _ := Fin.append_castAdd_natAdd

theorem oneDist (b : Bool) :
    hammingDist (oneBit b) (oneBit false)=(if b then 1 else 0) := by cases b <;> decide

theorem twoDist (a b : Bool) :
    hammingDist (twoBits a b) (twoBits false false) =
      (if a then 1 else 0)+(if b then 1 else 0) := by cases a <;> cases b <;> decide

theorem oneJumps (b : Bool) : jumps (oneBit b)=0 := by cases b <;> decide

theorem twoJumps (a b : Bool) : jumps (twoBits a b)=edge a b := by
  cases a <;> cases b <;> decide

theorem edgeBit (a : Fin 2) (b : Bool) :
    (if a≠bit b then 1 else 0 : ℕ)=edge (isOne a) b := by
  fin_cases a <;> cases b <;> decide

def oneEndpoint {m : ℕ} (y : Word (m+1)) : Word (m+2) :=
  Fin.append (m:=m+1) (n:=1) y (oneBit false)

def twoEndpoint {m : ℕ} (y : Word (m+1)) : Word (m+3) :=
  Fin.append (m:=m+1) (n:=2) y (twoBits false false)

set_option maxHeartbeats 1000000 in
private theorem endpoint_one_count {m k d : ℕ} (y : Word (m+1)) :
    outsideBall (m+2) k d (oneEndpoint y) =
      ∑ x : Word (m+1), oneCount (some (isOne (x (Fin.last m)))) none
        (jumps x) (hammingDist x y) k d := by
  unfold outsideBall
  rw [card_filter,← ((Equiv.prodCongr (Equiv.refl (Word (m+1))) oneEquiv).trans
    (appendChoice (m+1) 1)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have h (b : Bool) :
      indicator (hammingDist (Fin.append x (oneBit b)) (oneEndpoint y)≤d ∧
        k<jumps (Fin.append x (oneBit b))) =
      indicator (hammingDist x y+(if b then 1 else 0)≤d ∧
        k<oneJump (some (isOne (x (Fin.last m)))) none b (jumps x)) := by
    unfold oneEndpoint
    rw [hamming_append,oneDist,jumps_append x (oneBit b),oneJumps]
    have he : (if x (Fin.last m)≠oneBit b 0 then 1 else 0 : ℕ)=edge (isOne (x (Fin.last m))) b :=
      edgeBit _ _
    simp only [oneJump,oneDelta,exteriorEdge,Nat.add_zero,Nat.sub_zero,he]
    exact if_congr Iff.rfl rfl rfl
  change (∑ b : Bool, indicator (hammingDist (Fin.append x (oneBit b)) (oneEndpoint y)≤d ∧
        k<jumps (Fin.append x (oneBit b))))=_
  simp only [Fintype.univ_bool,sum_pair (by decide : true≠false),oneCount,h,if_true,if_false,
    Bool.false_eq_true,Nat.add_zero]
  ac_rfl

set_option maxHeartbeats 1000000 in
private theorem endpoint_two_count {m k d : ℕ} (y : Word (m+1)) :
    outsideBall (m+3) k d (twoEndpoint y) =
      ∑ x : Word (m+1), twoCount (some (isOne (x (Fin.last m)))) none
        (jumps x) (hammingDist x y) k d := by
  unfold outsideBall
  rw [card_filter,← ((Equiv.prodCongr (Equiv.refl (Word (m+1))) twoEquiv).trans
    (appendChoice (m+1) 2)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have h (a b : Bool) :
      indicator (hammingDist (Fin.append x (twoBits a b)) (twoEndpoint y)≤d ∧
        k<jumps (Fin.append x (twoBits a b))) =
      indicator (hammingDist x y+((if a then 1 else 0)+(if b then 1 else 0))≤d ∧
        k<twoJump (some (isOne (x (Fin.last m)))) none a b (jumps x)) := by
    unfold twoEndpoint
    rw [hamming_append,twoDist,jumps_append x (twoBits a b),twoJumps]
    have he : (if x (Fin.last m)≠twoBits a b 0 then 1 else 0 : ℕ)=edge (isOne (x (Fin.last m))) a :=
      edgeBit _ _
    simp only [twoJump,twoDelta,exteriorEdge,Nat.add_zero,Nat.sub_zero,he]
    rw [Nat.add_assoc,add_comm (edge a b)]
    exact if_congr Iff.rfl rfl rfl
  change (∑ b : Bool × Bool, indicator
    (hammingDist (Fin.append x (twoBits b.1 b.2)) (twoEndpoint y)≤d ∧
      k<jumps (Fin.append x (twoBits b.1 b.2))))=_
  simp only [Fintype.sum_prod_type,Fintype.univ_bool,sum_pair (by decide : true≠false),
    twoCount,h,if_true,if_false,Bool.false_eq_true,Nat.add_zero,zero_add,one_add_one_eq_two]
  ac_rfl

/-- The exact deletion identity for a zero pair at the right endpoint.
Both residual terms are displayed separately. -/
theorem endpoint_deletion_exact {m k d : ℕ} (y : Word (m+1)) (hk : 2≤k) (hd : 1≤d) :
    outsideBall (m+3) k d (twoEndpoint y) =
      outsideBall (m+2) k d (oneEndpoint y) + outsideBall (m+1) (k-2) (d-1) y +
      (∑ x : Word (m+1), lowResidual (some (isOne (x (Fin.last m)))) none
        (jumps x) (hammingDist x y) k d) +
      (∑ x : Word (m+1), boundaryResidual (some (isOne (x (Fin.last m)))) none
        (jumps x) (hammingDist x y) k d) := by
  rw [endpoint_two_count,endpoint_one_count]
  unfold outsideBall
  rw [card_filter,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have he : (hammingDist x y≤d-1) ↔ hammingDist x y+1≤d := by omega
  rw [deletion_exact_local _ _ _ _ _ _ hk (by simp)]
  simp only [he,indicator]


end RunCounts.Deletion
end


section
-- ResidualBound
open Finset OMA.S_mo_491521

namespace RunCounts.Deletion

theorem transition_distance_bound {m : ℕ} (x y : Word (m+1)) :
    jumps y≤jumps x+2*hammingDist x y := by
  have h := HammingLocal.exact_transition_deficit x y
  omega

/-- If the shortened center already has enough transitions, every
exterior word within distance d-2 contributes to the positive residual.
The estimate is uniform in the two adjacent symbols. -/
theorem residual_lower_of_large_center {m k d : ℕ} (y : Word (m+1))
    (left right : Word (m+1) → Option Bool)
    (hd : 2≤d) (hj : k+2*(d-2)<jumps y) :
    (univ.filter (fun x : Word (m+1) => hammingDist x y≤d-2)).card ≤
      ∑ x : Word (m+1),
        lowResidual (left x) (right x) (jumps x) (hammingDist x y) k d := by
  rw [card_filter]
  apply sum_le_sum
  intro x _
  by_cases h : hammingDist x y≤d-2
  · have hJ := transition_distance_bound x y
    have hk : k<oneJump (left x) (right x) true (jumps x) := by
      unfold oneJump
      omega
    have he : hammingDist x y+2≤d := by omega
    simp [h,lowResidual,indicator,hk,he]
  · simp [h]

theorem flat_pair_low_residual_threshold {m d : ℕ} (y : Word (m+1))
    (left right : Word (m+1) → Option Bool)
    (hd : 3≤d) (hj : 4*d-6≤jumps y) :
    (univ.filter (fun x : Word (m+1) => hammingDist x y≤d-2)).card ≤
      ∑ x : Word (m+1),
        lowResidual (left x) (right x) (jumps x) (hammingDist x y) (2*d-3) d :=
  residual_lower_of_large_center y left right (by omega) (by omega)


end RunCounts.Deletion
end


section
-- BallCardinality
open Finset

namespace RunCounts.Deletion

private theorem ne_eq_flip (a b : Fin 2) (h : a≠b) : a=b+1 := by
  fin_cases a <;> fin_cases b <;> first | decide | exact False.elim (h rfl)

private def changeEquiv {n : ℕ} (y : Word n) : Finset (Fin n) ≃ Word n where
  toFun S i := if i∈S then y i+1 else y i
  invFun x := univ.filter (fun i => x i≠y i)
  left_inv S := by
    ext i
    by_cases h : i∈S <;> simp [h]
  right_inv x := by
    funext i
    change (if i∈univ.filter (fun i => x i≠y i) then y i+1 else y i)=x i
    by_cases h : x i=y i
    · simp [h]
    · simp [h,(ne_eq_flip _ _ h).symm]

theorem hamming_sphere_choose {n : ℕ} (y : Word n) (d : ℕ) :
    (univ.filter (fun x : Word n => hammingDist x y=d)).card=n.choose d := by
  have hc : ((univ : Finset (Fin n)).powersetCard d).card=
      (univ.filter (fun x : Word n => hammingDist x y=d)).card := by
    apply card_equiv (changeEquiv y)
    intro S
    have hd : hammingDist (changeEquiv y S) y=S.card := by
      change ((changeEquiv y).symm ((changeEquiv y) S)).card=S.card
      rw [Equiv.symm_apply_apply]
    simp [hd]
  rw [←hc,card_powersetCard,card_univ,Fintype.card_fin]

theorem hamming_ball_ge_choose {n : ℕ} (y : Word n) (d : ℕ) :
    n.choose d≤(univ.filter (fun x : Word n => hammingDist x y≤d)).card := by
  rw [← hamming_sphere_choose y d]
  apply card_le_card
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx ⊢
  exact hx.le

/-- The same sphere count when all coordinates in a protected set are fixed. -/
theorem hamming_sphere_protected_choose {n : ℕ} (y : Word n) (d : ℕ)
    (Q : Finset (Fin n)) :
    (univ.filter (fun x : Word n => hammingDist x y = d ∧ ∀ i ∈ Q, x i = y i)).card =
      (n-Q.card).choose d := by
  classical
  have hcard : (univ \ Q).card = n-Q.card := by simp [card_sdiff_of_subset (subset_univ Q)]
  rw [← hcard, ← card_powersetCard]
  symm
  apply card_equiv (changeEquiv y)
  intro S
  have hd : hammingDist (changeEquiv y S) y = S.card := by
    change ((changeEquiv y).symm ((changeEquiv y) S)).card = S.card
    rw [Equiv.symm_apply_apply]
  simp only [mem_powersetCard,mem_filter,mem_univ,true_and,hd]
  constructor
  · rintro ⟨hS,hs⟩
    refine ⟨hs,fun i hi => ?_⟩
    have hc : i ∉ S := fun hm => (mem_sdiff.mp (hS hm)).2 hi
    simp [changeEquiv,hc]
  · rintro ⟨hs,hQ⟩
    refine ⟨?_,hs⟩
    intro i hi
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,fun hQi => ?_⟩
    have he := hQ i hQi
    simp [changeEquiv,hi] at he


end RunCounts.Deletion
end


section
-- InteriorDeletion
open Finset OMA.S_mo_491521

namespace RunCounts.Deletion

abbrev Sides (p q : ℕ) := Word (p+1) × Word (q+1)

def glue {p q : ℕ} (x : Sides p q) : Word ((p+1)+(q+1)) :=
  Fin.append (m:=p+1) (n:=q+1) x.1 x.2

def insertOne {p q : ℕ} (x : Sides p q) (b : Bool) : Word ((p+1)+1+(q+1)) :=
  joinThree x.1 (oneBit b) x.2

def insertTwo {p q : ℕ} (x : Sides p q) (a b : Bool) : Word ((p+1)+2+(q+1)) :=
  joinThree x.1 (twoBits a b) x.2

private def L {p q : ℕ} (x : Sides p q) : Option Bool := some (isOne (x.1 (Fin.last p)))

private def R {p q : ℕ} (x : Sides p q) : Option Bool := some (isOne (x.2 0))

private theorem edgePair (a b : Fin 2) :
    (if a≠b then 1 else 0 : ℕ) = edge (isOne a) (isOne b) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem reverseEdgeBit (a : Fin 2) (b : Bool) :
    (if bit b≠a then 1 else 0 : ℕ) = edge (isOne a) b := by
  fin_cases a <;> cases b <;> decide

private theorem glue_jumps {p q : ℕ} (x : Sides p q) :
    jumps (glue x)=jumps x.1+jumps x.2+exteriorEdge (L x) (R x) := by
  unfold glue
  rw [jumps_append x.1 x.2,edgePair]
  rfl

private theorem edge_symm (a b : Bool) : edge a b=edge b a := by
  cases a <;> cases b <;> decide

theorem insertOne_jumps {p q : ℕ} (x : Sides p q) (b : Bool) :
    jumps (insertOne x b)=oneJump (L x) (R x) b (jumps (glue x)) := by
  unfold insertOne
  rw [jumps_joinThree,glue_jumps,paddedJumps,oneJumps]
  have e₀ : (if oneBit b 0≠x.1 (Fin.last p) then 1 else 0 : ℕ) =
      edge (isOne (x.1 (Fin.last p))) b := reverseEdgeBit _ _
  have e₁ : (if oneBit b (Fin.last 0)≠x.2 0 then 1 else 0 : ℕ) =
      edge (isOne (x.2 0)) b := reverseEdgeBit _ _
  simp only [e₀,e₁,zero_add]
  let l := isOne (x.1 (Fin.last p))
  let r := isOne (x.2 0)
  change jumps x.1+jumps x.2+(edge l b+edge r b) =
    jumps x.1+jumps x.2+edge l r+(edge l b+edge b r-edge l r)
  rw [edge_symm b r]
  have hs : ∀ a c b : Bool, edge a c≤edge a b+edge c b := by decide
  have hh := hs l r b
  omega

theorem insertTwo_jumps {p q : ℕ} (x : Sides p q) (a b : Bool) :
    jumps (insertTwo x a b)=twoJump (L x) (R x) a b (jumps (glue x)) := by
  unfold insertTwo
  rw [jumps_joinThree,glue_jumps,paddedJumps,twoJumps]
  have e₀ : (if twoBits a b 0≠x.1 (Fin.last p) then 1 else 0 : ℕ) =
      edge (isOne (x.1 (Fin.last p))) a := reverseEdgeBit _ _
  have e₁ : (if twoBits a b (Fin.last 1)≠x.2 0 then 1 else 0 : ℕ) =
      edge (isOne (x.2 0)) b := reverseEdgeBit _ _
  simp only [e₀,e₁]
  let l := isOne (x.1 (Fin.last p))
  let r := isOne (x.2 0)
  change jumps x.1+jumps x.2+(edge a b+edge l a+edge r b) =
    jumps x.1+jumps x.2+edge l r+(edge l a+edge a b+edge b r-edge l r)
  rw [edge_symm b r]
  have hs : ∀ c e a b : Bool, edge c e≤edge c a+edge a b+edge e b := by decide
  have hh := hs l r a b
  omega

private theorem insertOne_dist {p q : ℕ} (x y : Sides p q) (b : Bool) :
    hammingDist (insertOne x b) (insertOne y false) =
      hammingDist (glue x) (glue y)+(if b then 1 else 0) := by
  unfold insertOne glue
  rw [hamming_joinThree,hamming_append,oneDist]

private theorem insertTwo_dist {p q : ℕ} (x y : Sides p q) (a b : Bool) :
    hammingDist (insertTwo x a b) (insertTwo y false false) =
      hammingDist (glue x) (glue y)+((if a then 1 else 0)+(if b then 1 else 0)) := by
  unfold insertTwo glue
  rw [hamming_joinThree,hamming_append,twoDist]

private def middleChoice {A : Type} {t : ℕ} (e : A ≃ Word t) (p q : ℕ) :
    Sides p q × A ≃ Word ((p+1)+t+(q+1)) :=
  (show Sides p q × A ≃ Word (p+1) × Word t × Word (q+1) from
    ⟨fun z => (z.1.1,e z.2,z.1.2),fun z => ((z.1,z.2.2),e.symm z.2.1),
      by intro z; simp,by intro z; simp⟩).trans (joinEquiv (p+1) t (q+1))

set_option maxHeartbeats 1000000 in
private theorem interior_one_count {p q k d : ℕ} (y : Sides p q) :
    outsideBall ((p+1)+1+(q+1)) k d (insertOne y false) =
      ∑ x : Sides p q, oneCount (L x) (R x) (jumps (glue x))
        (hammingDist (glue x) (glue y)) k d := by
  unfold outsideBall
  rw [card_filter,← (middleChoice oneEquiv p q).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ b : Bool, indicator (hammingDist (insertOne x b) (insertOne y false)≤d ∧
      k<jumps (insertOne x b)))=_
  simp only [insertOne_dist,insertOne_jumps,Fintype.univ_bool,sum_pair (by decide : true≠false),
    oneCount,if_true,if_false,Bool.false_eq_true,Nat.add_zero]
  ac_rfl

set_option maxHeartbeats 1000000 in
private theorem interior_two_count {p q k d : ℕ} (y : Sides p q) :
    outsideBall ((p+1)+2+(q+1)) k d (insertTwo y false false) =
      ∑ x : Sides p q, twoCount (L x) (R x) (jumps (glue x))
        (hammingDist (glue x) (glue y)) k d := by
  unfold outsideBall
  rw [card_filter,← (middleChoice twoEquiv p q).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ b : Bool × Bool, indicator
    (hammingDist (insertTwo x b.1 b.2) (insertTwo y false false)≤d ∧
      k<jumps (insertTwo x b.1 b.2)))=_
  simp only [insertTwo_dist,insertTwo_jumps,Fintype.sum_prod_type,Fintype.univ_bool,
    sum_pair (by decide : true≠false),twoCount,if_true,if_false,Bool.false_eq_true,
    Nat.add_zero,zero_add,one_add_one_eq_two]
  ac_rfl

def interiorResidual {p q : ℕ} (y : Sides p q) (k d : ℕ) : ℕ :=
  ∑ x : Sides p q, (lowResidual (L x) (R x) (jumps (glue x)) (hammingDist (glue x) (glue y)) k d +
    boundaryResidual (L x) (R x) (jumps (glue x)) (hammingDist (glue x) (glue y)) k d)

theorem interior_deletion_exact {p q k d : ℕ} (y : Sides p q) (hk : 2≤k) (hd : 1≤d) :
    outsideBall ((p+1)+2+(q+1)) k d (insertTwo y false false) =
      outsideBall ((p+1)+1+(q+1)) k d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (k-2) (d-1) (glue y) + interiorResidual y k d := by
  rw [interior_two_count,interior_one_count]
  unfold outsideBall interiorResidual
  rw [card_filter,← (appendChoice (p+1) (q+1)).sum_comp,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have he : (hammingDist (glue x) (glue y)≤d-1) ↔ hammingDist (glue x) (glue y)+1≤d := by omega
  change twoCount _ _ _ _ _ _ =
    oneCount _ _ _ _ _ _ + indicator (hammingDist (glue x) (glue y)≤d-1 ∧ k-2<jumps (glue x)) + _
  rw [deletion_exact_local _ _ _ _ _ _ hk (by simp [L])]
  simp only [he,indicator,add_assoc]

/-- The low-radius piece alone pays the binomial benchmark whenever
the shortened center has at least 4d-6 transitions. -/
theorem interior_residual_ge_benchmark {p q d : ℕ} (y : Sides p q)
    (hd : 3≤d) (hj : 4*d-6≤jumps (glue y)) :
    (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let f (z : Word n) :=
    lowResidual (L (E.symm z)) (R (E.symm z)) (jumps z)
      (hammingDist z (glue y)) (2*d-3) d
  have H : (univ.filter (fun z : Word n => hammingDist z (glue y)≤d-2)).card≤
      ∑ z : Word n, f z :=
    flat_pair_low_residual_threshold (m:=(p+1)+q) (glue y)
      (fun z => L (E.symm z)) (fun z => R (E.symm z)) hd hj
  have he (x : Sides p q) : E x=glue x := rfl
  have hf (x : Sides p q) :
      f (E x)=lowResidual (L x) (R x) (jumps (glue x))
        (hammingDist (glue x) (glue y)) (2*d-3) d := by
    simp only [f,E.symm_apply_apply]
    rw [he]
  calc
    _ ≤ n.choose (d-2) := Nat.choose_le_choose _ (Nat.sub_le _ _)
    _ ≤ (univ.filter (fun z : Word n => hammingDist z (glue y)≤d-2)).card :=
      hamming_ball_ge_choose (glue y) _
    _ ≤ ∑ z : Word n, f z := H
    _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
    _ ≤ interiorResidual y (2*d-3) d := by
      apply sum_le_sum
      intro x _
      rw [hf]
      apply Nat.le_add_right

/-- Protect both neighbors of a zero pair. Their contribution of two
new jumps after inserting a one lowers the transition threshold by two. -/
theorem interior_residual_protected_ge_benchmark {p q d : ℕ} (y : Sides p q)
    (hd : 3 ≤ d) (hyL : y.1 (Fin.last p) = 0) (hyR : y.2 0 = 0)
    (hj : 4*d-8 ≤ jumps (glue y)) :
    (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
  classical
  let n := (p+1)+(q+1)
  let i : Fin n := (Fin.last p).castAdd (q+1)
  let j : Fin n := (0 : Fin (q+1)).natAdd (p+1)
  let Q : Finset (Fin n) := {i,j}
  have hne : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp [i,j] at hv
  have hQ : Q.card = 2 := by simp [Q,hne]
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let good (z : Word n) : Prop :=
    hammingDist z (glue y) = d-2 ∧ ∀ a ∈ Q, z a = glue y a
  let : DecidablePred good := Classical.decPred good
  let f (z : Word n) := lowResidual (L (E.symm z)) (R (E.symm z)) (jumps z)
      (hammingDist z (glue y)) (2*d-3) d
  have hsupport (z : Word n) (hz : good z) : 1 ≤ f z := by
    have hl : L (E.symm z) = some false := by
      have hz₀ := hz.2 i (by simp [Q])
      have hval : glue y i = y.1 (Fin.last p) := Fin.append_left _ _ _
      rw [hval] at hz₀
      change some (isOne (z i)) = _
      rw [hz₀,hyL]
      rfl
    have hr : R (E.symm z) = some false := by
      have hz₀ := hz.2 j (by simp [Q])
      have hval : glue y j = y.2 0 := Fin.append_right _ _ _
      rw [hval] at hz₀
      change some (isOne (z j)) = _
      rw [hz₀,hyR]
      rfl
    have h := transition_distance_bound (m:=(p+1)+q) z (glue y)
    have he : hammingDist z (glue y)+2 ≤ d := by have := hz.1; omega
    have hJ : 2*d-3 < jumps z + 2 := by have := hz.1; omega
    change 1 ≤ lowResidual _ _ _ _ _ _
    rw [hl,hr]
    change 1 ≤ indicator (hammingDist z (glue y)+2 ≤ d ∧ 2*d-3 < jumps z+2)
    simp [indicator,he,hJ]
  have hsphere : (univ.filter good).card = (n-2).choose (d-2) := by
    let S := univ.filter (fun z : Word n => hammingDist z (glue y) = d-2 ∧
      ∀ a ∈ Q, z a = glue y a)
    have hS : univ.filter good = S := by
      ext z
      simp [S,good]
    rw [hS]
    have h := hamming_sphere_protected_choose (glue y) (d-2) Q
    rw [hQ] at h
    convert h using 1
    congr 1
    ext z
    simp [S]
    exact fun _ => Iff.rfl
  calc
    _ ≤ (n-2).choose (d-2) := Nat.choose_le_choose _ (by dsimp [n]; omega)
    _ = (univ.filter good).card := hsphere.symm
    _ ≤ ∑ z : Word n, f z := by
      rw [card_filter]
      apply sum_le_sum
      intro z _
      change (if good z then 1 else 0) ≤ f z
      by_cases hz : good z
      · rw [if_pos hz]
        exact hsupport z hz
      · rw [if_neg hz]
        exact Nat.zero_le _
    _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
    _ ≤ interiorResidual y (2*d-3) d := by
      apply sum_le_sum
      intro x _
      simp only [f,E.symm_apply_apply]
      exact Nat.le_add_right _ _


end RunCounts.Deletion
end


section
-- FlatDeletion
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts.Deletion

private theorem outside_cast {n m k d : ℕ} (h : n = m) (y : Word m) :
    outsideBall n k d (fun i => y (i.cast h)) = outsideBall m k d y := by
  subst m
  rfl

private def flipWord (n : ℕ) : Word n ≃ Word n where
  toFun x i := x i+1
  invFun x i := x i+1
  left_inv x := by
    funext i
    change (x i + 1) + 1 = x i
    generalize x i = b
    fin_cases b <;> decide
  right_inv x := by
    funext i
    change (x i + 1) + 1 = x i
    generalize x i = b
    fin_cases b <;> decide

private theorem outside_flip {n k d : ℕ} (y : Word n) :
    outsideBall n k d (flipWord n y) = outsideBall n k d y := by
  cases n with
  | zero => congr 1; funext i; exact i.elim0
  | succ n =>
    symm
    unfold outsideBall
    apply card_equiv (flipWord (n+1))
    intro x
    have hd : hammingDist (flipWord (n+1) x) (flipWord (n+1) y) = hammingDist x y :=
      hammingDist_comp (fun _ b => b+1) (fun _ _ _ e => add_right_cancel e)
    have hj : jumps (flipWord (n+1) x) = jumps x := jumps_complement x
    simp [hd,hj]

theorem outside_zero_eq_one (n k d : ℕ) :
    outsideBall n k d (fun _ => 0) = outsideBall n k d (fun _ => 1) := by
  have h := outside_flip (n:=n) (k:=k) (d:=d) (fun _ => 0)
  have he : flipWord n (fun _ => 0) = (fun _ => 1) := by
    funext i
    change (0 : Fin 2) + 1 = 1
    decide
  rw [he] at h
  exact h.symm

private def revWord (n : ℕ) : Word n ≃ Word n where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem outside_rev {m k d : ℕ} (y : Word (m+1)) :
    outsideBall (m+1) k d (revWord (m+1) y) = outsideBall (m+1) k d y := by
  symm
  unfold outsideBall
  apply card_equiv (revWord (m+1))
  intro x
  have hd : hammingDist (revWord (m+1) x) (revWord (m+1) y) = hammingDist x y := by
    unfold hammingDist
    apply card_equiv Fin.revPerm
    intro i
    simp only [revWord,Equiv.coe_fn_mk,Fin.revPerm_apply,mem_filter,mem_univ,true_and]
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hj : jumps (revWord (m+1) x) = jumps x := by
    rw [adjacent_sum,adjacent_sum]
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    simp only [revWord,Equiv.coe_fn_mk,Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply]
    exact if_congr ne_comm rfl rfl
  simp [hd,hj]

def CanDelete (n k d : ℕ) (y : Word n) : Prop :=
  ∃ a : Word (n-1), ∃ b : Word (n-2),
    outsideBall (n-1) k d a + outsideBall (n-2) (k-2) (d-1) b ≤ outsideBall n k d y

private theorem canDelete_cast {n m k d : ℕ} (h : n = m) (y : Word m) :
    CanDelete n k d (fun i => y (i.cast h)) ↔ CanDelete m k d y := by
  subst m
  rfl

private theorem canDelete_right {m k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (y : Word (m+3)) (hy : ∀ i : Fin 2, y (i.natAdd (m+1)) = 0) :
    CanDelete (m+3) k d y := by
  let b (i : Fin (m+1)) := y (i.castAdd 2)
  have hY : y = twoEndpoint b := by
    funext i
    induction i using Fin.addCases (m:=m+1) (n:=2) with
    | left i => simp [twoEndpoint,b]
    | right i =>
      rw [hy,twoEndpoint,Fin.append_right]
      fin_cases i <;> decide
  have h := endpoint_deletion_exact b hk hd
  rw [← hY] at h
  refine ⟨oneEndpoint b,b,?_⟩
  change outsideBall (m+2) k d (oneEndpoint b) + outsideBall (m+1) (k-2) (d-1) b ≤ _
  omega

private theorem canDelete_inside {p q k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (y : Word ((p+1)+2+(q+1)))
    (hy : ∀ i : Fin 2, y ((i.natAdd (p+1)).castAdd (q+1)) = 0) :
    CanDelete ((p+1)+2+(q+1)) k d y := by
  let E := joinEquiv (p+1) 2 (q+1)
  let x : Sides p q := ((E.symm y).1, (E.symm y).2.2)
  have hmid : (E.symm y).2.1 = twoBits false false := by
    funext i
    change y ((i.natAdd (p+1)).castAdd (q+1)) = _
    rw [hy]
    fin_cases i <;> decide
  have hY : y = insertTwo x false false := by
    have h := E.apply_symm_apply y
    change joinThree (E.symm y).1 (E.symm y).2.1 (E.symm y).2.2 = y at h
    rw [hmid] at h
    exact h.symm
  have he₁ : (p+1)+1+(q+1) = (p+1)+2+(q+1)-1 := by omega
  have he₂ : (p+1)+(q+1) = (p+1)+2+(q+1)-2 := by omega
  refine ⟨fun i => insertOne x false (i.cast he₁.symm),
    fun i => glue x (i.cast he₂.symm), ?_⟩
  rw [outside_cast, outside_cast, hY]
  have h := interior_deletion_exact x hk hd
  omega

private theorem canDelete_at {p q k d : ℕ} (hm : 3 ≤ p+2+q)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (y : Word (p+2+q))
    (hy : ∀ i : Fin 2, y ((i.natAdd p).castAdd q) = 0) :
    CanDelete (p+2+q) k d y := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      have hn : 0+2+(q+1) = q+3 := by omega
      let z (i : Fin (q+3)) := y (i.cast hn.symm)
      apply (canDelete_cast hn.symm y).mp
      change CanDelete (q+3) k d z
      have hzero (i : Fin 2) : revWord (q+3) z (i.natAdd (q+1)) = 0 := by
        change y (((i.natAdd (q+1)).rev).cast hn.symm) = 0
        have hidx : ((i.natAdd (q+1)).rev).cast hn.symm = (i.rev.natAdd 0).castAdd (q+1) := by
          apply Fin.ext
          simp [Fin.val_rev]
          omega
        rw [hidx,hy]
      obtain ⟨a,b,h⟩ := canDelete_right hk hd (revWord (q+3) z) hzero
      rw [outside_rev] at h
      exact ⟨a,b,h⟩
  | succ p =>
    cases q with
    | zero => exact canDelete_right hk hd y hy
    | succ q => exact canDelete_inside hk hd y hy

/-- Deleting one or both bits of a flat pair gives a two-term lower bound
for the outside count of the original word. -/
theorem flat_pair_deletion {n k d : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (y : Word n) (hy : HasFlat y) : CanDelete n k d y := by
  obtain ⟨i,j,hij,hij'⟩ := hy
  let p := i.val
  let q := n-(p+2)
  have hn' : p+2+q=n := by dsimp [p,q]; omega
  let z (j : Fin (p+2+q)) := y (j.cast hn')
  apply (canDelete_cast hn' y).mp
  change CanDelete (p+2+q) k d z
  have hpair (a : Fin 2) : z ((a.natAdd p).castAdd q) = y i := by
    have h0 : (((0 : Fin 2).natAdd p).castAdd q).cast hn' = i := rfl
    have h1 : (((1 : Fin 2).natAdd p).castAdd q).cast hn' = j := Fin.ext (by simpa [p,Nat.add_comm] using hij.symm)
    fin_cases a
    · exact congrArg y h0
    · exact (congrArg y h1).trans hij'.symm
  rcases em (y i = 0) with h0|h0
  · apply canDelete_at (by omega) hk hd z
    intro a
    rw [hpair,h0]
  · have h1 : y i = 1 := by
      generalize y i = b at *
      fin_cases b <;> simp_all
    have h (a : Fin 2) : flipWord (p+2+q) z ((a.natAdd p).castAdd q) = 0 := by
      change z ((a.natAdd p).castAdd q) + 1 = 0
      rw [hpair,h1]
      decide
    obtain ⟨a,b,hab⟩ := canDelete_at (by omega) hk hd (flipWord (p+2+q) z) h
    rw [outside_flip] at hab
    exact ⟨a,b,hab⟩


end RunCounts.Deletion
end


section
-- UpperDiagonal
open Finset OMA.S_mo_491521 HammingR5Edges

namespace RunCounts.Deletion

private theorem zero_outside_eq_zero {m k d : ℕ} (hk : 2*d ≤ k) :
    outsideBall (m+1) k d (fun _ => 0) = 0 := by
  rw [outsideBall, card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  have h := transition_distance_bound (fun _ => 0) x
  simp only [adjacent_sum (fun _ : Fin (m+1) => (0 : Fin 2)), ne_self_iff_false,
    ite_false, sum_const_zero, zero_add] at h
  rw [hammingDist_comm] at h
  omega

private theorem zero_endpoint_exact (m k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hs : 2*d ≤ k+2) :
    outsideBall (m+3) k d (fun _ => 0) =
      outsideBall (m+2) k d (fun _ => 0) +
      outsideBall (m+1) (k-2) (d-1) (fun _ => 0) := by
  have h0 : oneEndpoint (fun _ : Fin (m+1) => 0) = fun _ => 0 := by
    funext i
    induction i using Fin.addCases (m:=m+1) (n:=1) with
    | left i => exact Fin.append_left _ _ i
    | right i => exact Fin.append_right _ _ i
  have h1 : twoEndpoint (fun _ : Fin (m+1) => 0) = fun _ => 0 := by
    funext i
    induction i using Fin.addCases (m:=m+1) (n:=2) with
    | left i => exact Fin.append_left _ _ i
    | right i =>
      rw [twoEndpoint,Fin.append_right]
      fin_cases i <;> decide
  have H := endpoint_deletion_exact (m:=m) (k:=k) (d:=d) (fun _ => 0) hk hd
  rw [h0,h1] at H
  rw [H]
  have hweight (x : Word (m+1)) : jumps x ≤ 2*hammingDist x (fun _ => 0) := by
    have h := transition_distance_bound (fun _ => 0) x
    rw [hammingDist_comm] at h
    simpa [adjacent_sum (fun _ : Fin (m+1) => (0 : Fin 2))] using h
  have hlo (x : Word (m+1)) :
      lowResidual (some (isOne (x (Fin.last m)))) none
        (jumps x) (hammingDist x (fun _ => 0)) k d = 0 := by
    have hj := hweight x
    have hδ : ∀ b : Bool, oneDelta (some b) none true ≤ 1 := by decide
    have hb := hδ (isOne (x (Fin.last m)))
    unfold lowResidual indicator oneJump
    split_ifs <;> omega
  have hhi (x : Word (m+1)) :
      boundaryResidual (some (isOne (x (Fin.last m)))) none
        (jumps x) (hammingDist x (fun _ => 0)) k d = 0 := by
    by_cases hb : x (Fin.last m) = 1
    · have hZ : (Fin.append (fun _ : Fin (m+1) => (0 : Fin 2)) (oneBit false)) =
          fun _ => 0 := h0
      have h := transition_distance_bound (fun _ => 0) (oneEndpoint x)
      rw [hammingDist_comm, ← hZ] at h
      change jumps (oneEndpoint x) ≤
        jumps (oneEndpoint (fun _ => 0)) +
          2*hammingDist (oneEndpoint x) (oneEndpoint (fun _ => 0)) at h
      unfold oneEndpoint at h
      have h0bit : oneBit false 0 = 0 := rfl
      have hJ : jumps x + 1 ≤ 2 * hammingDist x (fun _ => 0) := by
        simpa [jumps_append,hb,oneJumps,hamming_append,h0bit,
          adjacent_sum (fun _ : Fin (m+1) => (0 : Fin 2))] using h
      have hbad : ¬ (hammingDist x (fun _ => 0) < d ∧ jumps x = k) := by omega
      simp [boundaryResidual,indicator,isOne,hb,hbad]
    · simp [boundaryResidual,indicator,isOne,hb]
  simp [hlo,hhi]

private theorem volume_cutoff_zero_local (m d : ℕ) (y : Word (m+1)) (hd : 2*d < m+1) :
    volume (m+1) 0 d y ≤ volume (m+1) 0 d (fun _ => 1) := by
  have h := volume_middle_partition (m+1) 0 d y hd
  have hj : (univ.filter (fun x : Word (m+1) => jumps x≤0)).card ≤ 2 := by
    simpa [jumpClass] using jumpClass_zero_le_two m
  have hp : 0 < volume (m+1) 0 d (fun _ => 1) := by
    unfold volume
    exact card_pos.mpr ⟨fun _ => 1, by simp [adjacent_sum]⟩
  omega

/-- The original volume inequality for the two cutoffs immediately below
the maximum jump count attainable near a constant center, and all larger cutoffs. -/
theorem volume_upper_diagonal (n k d : ℕ) (y : Word n)
    (hd : 2*d < n) (hs : 2*d ≤ k+2) :
    volume n k d y ≤ volume n k d (fun _ => 1) := by
  induction n using Nat.strong_induction_on generalizing k d with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases hk : 2*d ≤ k
      · apply (volume_le_iff_outside_ge y).mpr
        rw [← outside_zero_eq_one, zero_outside_eq_zero hk]
        exact Nat.zero_le _
      by_cases h0 : k=0
      · subst k
        exact volume_cutoff_zero_local n d y hd
      by_cases h1 : k=1
      · subst k
        exact volume_cutoff_one (n+1) d y hd
      by_cases hm : n+1=2*d+1
      · have he : n=2*d := by omega
        subst n
        exact (volume_at_odd_half k d y (fun _ => 1)).le
      by_cases hf : HasFlat y
      · obtain ⟨a,b,hab⟩ := flat_pair_deletion (k:=k) (d:=d) (by omega) (by omega) (by omega) y hf
        have ha := (volume_le_iff_outside_ge a).mp
          (ih (n+1-1) (by omega) k d a (by omega) hs)
        have hb := (volume_le_iff_outside_ge b).mp
          (ih (n+1-2) (by omega) (k-2) (d-1) b (by omega) (by omega))
        obtain ⟨m,hm⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
        subst n
        have hZ := zero_endpoint_exact m k d (by omega) (by omega) hs
        rw [outside_zero_eq_one, outside_zero_eq_one, outside_zero_eq_one] at hZ
        apply (volume_le_iff_outside_ge y).mpr
        change outsideBall (m+2) k d a + outsideBall (m+1) (k-2) (d-1) b ≤ _ at hab
        change outsideBall (m+2) k d (fun _ => 1) ≤ outsideBall (m+2) k d a at ha
        change outsideBall (m+1) (k-2) (d-1) (fun _ => 1) ≤
          outsideBall (m+1) (k-2) (d-1) b at hb
        change outsideBall (m+3) k d (fun _ => 1) ≤ _
        omega
      · exact volume_of_no_flat (n+1) k d y (by omega) hd hf

/-- Identify just the lower-cutoff, nonalternating cases of the original statement. -/
theorem main_from_lower_flat
    (lower : ∀ (n k d : ℕ) (y : Word n), 2 ≤ k → k+3 ≤ 2*d → k ≤ n-1 →
      2*d < n → HasFlat y → volume n k d y ≤ volume n k d (fun _ => 1)) :
    ∀ (n k d : ℕ) (y : Word n), k ≤ n-1 → 2*d < n →
      volume n k d y ≤ volume n k d (fun _ => 1) := by
  intro n k d y hk hd
  by_cases hs : 2*d ≤ k+2
  · exact volume_upper_diagonal n k d y hd hs
  by_cases hf : HasFlat y
  · by_cases h0 : k=0
    · subst k
      cases n with
      | zero => omega
      | succ n => exact volume_cutoff_zero_local n d y hd
    by_cases h1 : k=1
    · subst k
      exact volume_cutoff_one n d y hd
    exact lower n k d y (by omega) (by omega) hk hd hf
  · exact volume_of_no_flat n k d y hk hd hf


end RunCounts.Deletion
end


open Finset OMA.S_mo_491521 HammingR5Edges RunCounts RunCounts.Deletion

/- Radius-three shell bound adapted from para1lel's cutoff-three
argument in https://github.com/lefttosolve2/open-math-agents/pull/227400. -/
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

theorem radius_three_ball_card {N : ℕ} (z : Fin N → Fin 2) (r : ℕ) :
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
    rw [← radius_three_ball_card z]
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
    rw [← radius_three_ball_card z]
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


section
open Finset OMA.S_mo_491521

private theorem end_shell_radius_three (m : ℕ) (y : Fin (m+1) → Fin 2) (hn : 6 ≤ m+1) :
    m+1-3 ≤
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y≤1 ∧ 3≤jumps x)).card +
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y=2 ∧ jumps x=3 ∧ x (Fin.last m)=1)).card := by
  let E : (Fin (m+1) → Fin 2) ≃ (Fin (m+1) → Fin 2) :=
    ⟨fun x i => x i.rev, fun x i => x i.rev,
      fun x => by funext i; simp, fun x => by funext i; simp⟩
  have hJ (x : Fin (m+1) → Fin 2) : jumps (E x)=jumps x := by
    rw [R5Endpoint.R5PathEdges.adjacent_sum,R5Endpoint.R5PathEdges.adjacent_sum]
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    simp only [E,Equiv.coe_fn_mk,Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply]
    exact if_congr ne_comm rfl rfl
  have hD (x : Fin (m+1) → Fin 2) : hammingDist (E x) (E y)=hammingDist x y := by
    unfold hammingDist
    apply card_equiv Fin.revPerm
    intro i
    simp [E]
  have hEnd (x : Fin (m+1) → Fin 2) : E x 0=x (Fin.last m) := by simp [E,Fin.rev_zero]
  have hSame (k r : ℕ) : volume (m+1) k r (E y)=volume (m+1) k r y := by
    symm
    unfold volume
    apply card_equiv E
    intro x
    simp [hJ,hD]
  have hShell :
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x (E y)=2 ∧ jumps x=3 ∧ x 0≠0)).card =
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y=2 ∧ jumps x=3 ∧ x (Fin.last m)=1)).card := by
    symm
    apply card_equiv E
    intro x
    have hb (b : Fin 2) : b≠0 ↔ b=1 := by fin_cases b <;> decide
    simp [hJ,hD,hEnd,hb]
  have hsmall :
      volume (m+1) 2 1 y ≤ 4 +
       (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y=2 ∧ jumps x=3 ∧ x (Fin.last m)=1)).card := by
    obtain ⟨a,rfl⟩ : ∃ a, m=a+2 := ⟨m-2,by omega⟩
    have h := HammingThree.cutoff_three_both_anchors a 1 0 (E y) (by omega)
    change volume (a+3) 2 1 (E y) ≤ 4 + _ at h
    rw [hSame,hShell] at h
    exact h
  have hp := card_filter_add_card_filter_not
    (s:=univ.filter fun x : Fin (m+1) → Fin 2 => hammingDist x y≤1) (fun x => jumps x≤2)
  have he :
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y≤1)).card=m+2 := by
    rw [radius_three_ball_card]
    simp [Finset.sum_range_succ] <;> omega
  have hpart : volume (m+1) 2 1 y +
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y≤1 ∧ 3≤jumps x)).card =
      m+2 := by
    rw [←he]
    simpa only [volume,filter_filter,and_comm,not_le,Nat.succ_le_iff] using hp
  omega

end

theorem OMA.solution : OMA.R_mo_491521_R5.H3 := by
  refine ⟨?_,end_shell_radius_three⟩
  intro n k d y hk hd hb
  by_cases hk1 : k ≤ 1
  · rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · cases n with
      | zero => omega
      | succ m =>
        have h := volume_middle_partition (m+1) 0 d y hd
        have hj : (univ.filter (fun x : Word (m+1) => jumps x ≤ 0)).card ≤ 2 := by
          simpa [jumpClass] using jumpClass_zero_le_two m
        have hp : 0 < volume (m+1) 0 d (fun _ => 1) := by
          unfold volume
          exact card_pos.mpr ⟨fun _ => 1, by simp [adjacent_sum]⟩
        omega
    · exact volume_cutoff_one n d y hd
  · rcases hb with hbad | hupper | hmid | ⟨heven,hdiag⟩ | halt
    · exact (hk1 hbad).elim
    · exact volume_upper_diagonal n k d y hd hupper
    · subst n
      exact (volume_at_odd_half k d y (fun _=>1)).le
    · subst n
      subst k
      exact RunCounts.ThreeShell.volume_near_middle_three d (by omega) y
    · exact volume_of_no_flat n k d y hk hd halt
