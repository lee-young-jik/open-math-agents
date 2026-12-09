import OMAStatements.S_mo_491521
import Mathlib

/- The high-transition deletion cases use Rainbows4Blood's transition
identities from R2 and the flat-pair deletion approach from Ho2ru's
public mo-491521 agent brief. -/
namespace R5Endpoint
namespace R5PathEdges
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
end R5PathEdges

section
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges HammingLocal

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

private noncomputable def fintypeWordClass (first : Bool) (p q a b : ℕ)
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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open OMA.S_mo_491521 R5PathEdges HammingLocal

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges HammingBlock HammingLocal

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
open Finset OMA.S_mo_491521 R5PathEdges HammingLocal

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

/-- Alternate the bit added at consecutive coordinates. -/
private def alternatingToggle {n : ℕ} (x : Word n) : Word n :=
  fun i => x i + ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

theorem alternatingToggle_dist {n : ℕ} (x y : Word n) :
    hammingDist (alternatingToggle x) (alternatingToggle y) = hammingDist x y := by
  unfold alternatingToggle
  exact hammingDist_comp (x:=x) (y:=y)
    (fun (i : Fin n) (b : Fin 2) => b + (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun _ _ _ h => add_right_cancel h)

private theorem add_bit_twice (a b : Fin 2) : (a+b)+b=a := by
  fin_cases a <;> fin_cases b <;> decide

private def alternatingToggleEquiv (n : ℕ) : Word n ≃ Word n where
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
private def middleShell (n k d : ℕ) (y : Word n) : ℕ :=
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
namespace RunCounts.ThreeShell

/-- A block's endpoints are consecutive heights, represented by their sum
and by the signed change from the first to the second. Heights are
centered at half of the walk's total. -/
private def admissible (p u e : ℤ) : Prop :=
  (e = 1 ∨ e = -1) ∧ (u-e) % 4 = p

private def near (u : ℤ) : Prop := u = 1 ∨ u = -1

private def excess (u v e f : ℤ) : Prop :=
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
private def assignmentCount (a : ℤ) : ℕ :=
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
open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A triple is charged only when it contains a far vertex and two
different near vertices joined to it by excess edges. -/
private def chargedTriples (E : Finset (α × α)) : Finset (Finset α) := by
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
open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [DecidableEq α]

private def excessPairs (E : Finset (α × α)) : Finset (Finset α) :=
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
open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [LinearOrder α]

private def holdsAt (u z : ℤ) : Prop := u=2*z+1 ∨ u=2*z-1

private instance (u z : ℤ) : Decidable (holdsAt u z) := by unfold holdsAt; infer_instance

private def pairCount (u v e f : ℤ) : ℕ :=
  (if holdsAt v e then 1 else 0) + (if holdsAt u (-f) then 1 else 0)

private def singleWeight (u : ℤ) : ℕ := if holdsAt u 0 then 1 else 0

private def pairWeight (u e : α → ℤ) (s : Finset α) : ℕ :=
  match s.sort with
  | [i,j] => pairCount (u i) (u j) (e i) (e j)
  | _ => 0

private def tripleWeight (u : α → ℤ) (s : Finset α) : ℕ :=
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
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

private def sign (b : Fin 2) : ℤ := if b=1 then 1 else -1

private def walkHeight {n : ℕ} (y : Word n) (t : ℕ) : ℤ :=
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

private def blockMidpointTwice {m : ℕ} (y : Word (2*m)) (i : Fin m) : ℤ :=
  walkHeight y (2*i.val) + walkHeight y (2*i.val+1) - walkHeight y (2*m)

private def blockStep {m : ℕ} (y : Word (2*m)) (i : Fin m) : ℤ :=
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

private def cutOne {n : ℕ} (a : ℕ) : Word n :=
  fun i => if i.val < a then 1 else 0

private def cutThree {n : ℕ} (a b c : ℕ) : Word n :=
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
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.ThreeShell

/-- Traverse from the final zero, flipping once for every cut strictly ahead. -/
private def wordOfCuts {n : ℕ} (T : Finset (Fin n)) : Word n :=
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
private def internalCuts {q : ℕ} (x : Word (q+1)) : Finset (Fin (q+1)) :=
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
private def oddCutsOfWord {q : ℕ} (x : Word (q+1)) : Finset (Fin (q+1)) :=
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
private def smallCutEquiv (q : ℕ) :
    {T : Finset (Fin (q+1)) // T.card=1 ∨ T.card=3} ≃
      {x : Word (q+1) // jumps x≤3 ∧ x (Fin.last q)=0} where
  toFun T := ⟨wordOfCuts T.1,wordOfCuts_small T.1 T.2,wordOfCuts_last T.1⟩
  invFun x := ⟨oddCutsOfWord x.1,oddCuts_card_small x.1 x.2.1⟩
  left_inv T := Subtype.ext (oddCutsOfWord_wordOfCuts T.1 (by have := T.2; omega))
  right_inv x := Subtype.ext (wordOfCuts_oddCutsOfWord x.1 x.2.2)


end RunCounts.ThreeShell
end

section
open Finset OMA.S_mo_491521 R5PathEdges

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
open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

/-- The block containing a cut, with adjacent positions grouped in pairs. -/
private def cutBlock {m : ℕ} (t : Fin (2*m)) : Fin m :=
  ⟨t.val/2,by have := t.isLt; omega⟩

private def blockCut {m : ℕ} (i : Fin m) (b : Bool) : Fin (2*m) :=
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

private def centralCuts {m : ℕ} (y : Word (2*m)) : Finset (Finset (Fin (2*m))) :=
  univ.filter fun T => (T.card=1 ∨ T.card=3) ∧ hammingDist (wordOfCuts T) y=m

private def blockSupport {m : ℕ} (T : Finset (Fin (2*m))) : Finset (Fin m) :=
  T.image cutBlock

private def centralFiber {m : ℕ} (y : Word (2*m)) (S : Finset (Fin m)) :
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
namespace RunCounts.Deletion

private def edge (a b : Bool) : ℕ := if a=b then 0 else 1

private def exteriorEdge (a b : Option Bool) : ℕ :=
  match a,b with
  | some u,some v => edge u v
  | _,_ => 0

private def oneDelta (a b : Option Bool) (z : Bool) : ℕ :=
  exteriorEdge a (some z) + exteriorEdge (some z) b - exteriorEdge a b

private def twoDelta (a b : Option Bool) (u v : Bool) : ℕ :=
  exteriorEdge a (some u) + edge u v + exteriorEdge (some v) b - exteriorEdge a b

private def oneJump (a b : Option Bool) (z : Bool) (j : ℕ) : ℕ := j+oneDelta a b z

private def twoJump (a b : Option Bool) (u v : Bool) (j : ℕ) : ℕ := j+twoDelta a b u v

private def indicator (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

private def oneCount (a b : Option Bool) (j e k d : ℕ) : ℕ :=
  indicator (e≤d ∧ k<oneJump a b false j) +
    indicator (e+1≤d ∧ k<oneJump a b true j)

private def twoCount (a b : Option Bool) (j e k d : ℕ) : ℕ :=
  indicator (e≤d ∧ k<twoJump a b false false j) +
    indicator (e+1≤d ∧ k<twoJump a b false true j) +
    indicator (e+1≤d ∧ k<twoJump a b true false j) +
    indicator (e+2≤d ∧ k<twoJump a b true true j)

private def lowResidual (a b : Option Bool) (j e k d : ℕ) : ℕ :=
  indicator (e+2≤d ∧ k<oneJump a b true j)

private def boundaryResidual (a b : Option Bool) (j e k d : ℕ) : ℕ :=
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
open Finset OMA.S_mo_491521

namespace RunCounts.Deletion

private def outsideBall (n k d : ℕ) (y : Word n) : ℕ :=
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

private def HasFlat {n : ℕ} (y : Word n) : Prop :=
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
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

private def bit (b : Bool) : Fin 2 := if b then 1 else 0

private def isOne (b : Fin 2) : Bool := decide (b=1)

private theorem bit_isOne (b : Fin 2) : bit (isOne b)=b := by fin_cases b <;> decide

private theorem isOne_bit (b : Bool) : isOne (bit b)=b := by cases b <;> decide

private def oneBit (b : Bool) : Word 1 := fun _ => bit b

private def twoBits (a b : Bool) : Word 2 := Fin.cases (bit a) (fun _ => bit b)

private def oneEquiv : Bool ≃ Word 1 where
  toFun := oneBit
  invFun x := isOne (x 0)
  left_inv a := isOne_bit a
  right_inv x := by
    funext i
    rw [Fin.eq_zero i]
    exact bit_isOne _

private def twoEquiv : Bool × Bool ≃ Word 2 where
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

private def appendChoice (p q : ℕ) : Word p × Word q ≃ Word (p+q) where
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

private def oneEndpoint {m : ℕ} (y : Word (m+1)) : Word (m+2) :=
  Fin.append (m:=m+1) (n:=1) y (oneBit false)

private def twoEndpoint {m : ℕ} (y : Word (m+1)) : Word (m+3) :=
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
open Finset OMA.S_mo_491521

namespace RunCounts.Deletion

private theorem oneEndpoint_zero (m : ℕ) :
    oneEndpoint (fun _ : Fin (m+1) => 0) = fun _=>0 := by
  funext i
  induction i using Fin.addCases (m:=m+1) (n:=1) with
  | left a => exact Fin.append_left _ _ a
  | right a => exact Fin.append_right _ _ a

private theorem twoEndpoint_zero (m : ℕ) :
    twoEndpoint (fun _ : Fin (m+1) => 0) = fun _=>0 := by
  funext i
  induction i using Fin.addCases (m:=m+1) (n:=2) with
  | left a => exact Fin.append_left _ _ a
  | right a =>
    rw [twoEndpoint,Fin.append_right]
    fin_cases a <;> decide

/-- The endpoint residual of a constant center on k=2d-3 comes
entirely from the upper, endpoint-conditioned correction. -/
theorem constant_endpoint_residual (m d : ℕ) (hd : 3≤d) :
    outsideBall (m+3) (2*d-3) d (fun _=>0) =
      outsideBall (m+2) (2*d-3) d (fun _=>0) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>0) +
      (univ.filter (fun x : Word (m+1) => hammingDist x (fun _=>0)=d-1 ∧
        jumps x=2*d-3 ∧ x (Fin.last m)=1)).card := by
  have H := endpoint_deletion_exact
    (m:=m) (k:=2*d-3) (d:=d) (fun _=>0) (by omega) (by omega)
  rw [oneEndpoint_zero,twoEndpoint_zero] at H
  have hsub : (2*d-3)-2=2*(d-1)-3 := by omega
  rw [hsub] at H
  rw [H,card_filter]
  simp only [add_assoc]
  congr 1
  have hweight (x : Word (m+1)) : jumps x≤2*hammingDist x (fun _=>0) := by
    have H := transition_distance_bound (fun _=>0) x
    have hj : jumps (fun _ : Fin (m+1)=>0)=0 := by simp [R5PathEdges.adjacent_sum]
    rw [hj,zero_add,hammingDist_comm] at H
    exact H
  have hlo (x : Word (m+1)) :
      lowResidual (some (decide (x (Fin.last m)=1))) none
        (jumps x) (hammingDist x (fun _=>0)) (2*d-3) d = 0 := by
    have hj := hweight x
    have hdelta : ∀ b : Bool, oneDelta (some b) none true≤1 := by decide
    have hδ := hdelta (decide (x (Fin.last m)=1))
    unfold lowResidual indicator oneJump
    split_ifs <;> omega
  have hhi (x : Word (m+1)) :
      boundaryResidual (some (decide (x (Fin.last m)=1))) none
        (jumps x) (hammingDist x (fun _=>0)) (2*d-3) d =
      (if hammingDist x (fun _=>0)=d-1 ∧ jumps x=2*d-3 ∧ x (Fin.last m)=1 then 1 else 0) := by
    have hj := hweight x
    by_cases hx : x (Fin.last m)=1 <;>
      simp [boundaryResidual,indicator,hx] <;> split_ifs <;> omega
  have hl := sum_congr (s₁:=univ) rfl (fun (x : Word (m+1)) _ => hlo x)
  have hh := sum_congr (s₁:=univ) rfl (fun (x : Word (m+1)) _ => hhi x)
  simp only [sum_const_zero] at hl
  simp only [isOne] at *
  rw [hl,hh,zero_add]


end RunCounts.Deletion
end

section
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
open Finset OMA.S_mo_491521

namespace RunCounts.Deletion

private abbrev Sides (p q : ℕ) := Word (p+1) × Word (q+1)

private def glue {p q : ℕ} (x : Sides p q) : Word ((p+1)+(q+1)) :=
  Fin.append (m:=p+1) (n:=q+1) x.1 x.2

private def insertOne {p q : ℕ} (x : Sides p q) (b : Bool) : Word ((p+1)+1+(q+1)) :=
  joinThree x.1 (oneBit b) x.2

private def insertTwo {p q : ℕ} (x : Sides p q) (a b : Bool) : Word ((p+1)+2+(q+1)) :=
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

private def interiorResidual {p q : ℕ} (y : Sides p q) (k d : ℕ) : ℕ :=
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
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

private def reverseWord (n : ℕ) : Word n ≃ Word n where
  toFun x := fun i => x i.rev
  invFun x := fun i => x i.rev
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem reversal_jumps {m : ℕ} (x : Word (m+1)) :
    jumps (reverseWord (m+1) x)=jumps x := by
  rw [adjacent_sum,adjacent_sum]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp only [reverseWord,Equiv.coe_fn_mk,Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply]
  exact if_congr ne_comm rfl rfl

private theorem reversal_distance_const {n : ℕ} (x : Word n) (b : Fin 2) :
    hammingDist (reverseWord n x) (fun _=>b)=hammingDist x (fun _=>b) := by
  unfold hammingDist
  apply card_equiv Fin.revPerm
  intro i
  simp only [reverseWord,Equiv.coe_fn_mk,mem_filter,mem_univ,true_and,Fin.revPerm_apply]
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem opposite_distance {n : ℕ} (x : Word n) :
    hammingDist x (fun _=>0)+hammingDist x (fun _=>1)=n := by
  have h (b : Fin 2) : b≠1 ↔ ¬b≠0 := by fin_cases b <;> decide
  simpa [hammingDist,h] using
    (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i≠0))

theorem constant_residual_count (m d : ℕ) (hd : 3≤d) (hm : d ≤ m+1) :
    (univ.filter (fun x : Word (m+1) => hammingDist x (fun _=>0)=d-1 ∧
        jumps x=2*d-3 ∧ x (Fin.last m)=1)).card = (m+1-d).choose (d-2) := by
  let q : ℕ := m+1-(d-1)
  have H := card_project_run_class m (d-1) q (d-1) (d-1) 1
    (by dsimp [q]; omega) (by omega) (by dsimp [q]; omega)
    (by omega) (by omega) (Or.inl rfl)
  have hrev :
      (univ.filter (fun x : Word (m+1) => hammingDist x (fun _=>0)=d-1 ∧
        jumps x=2*d-3 ∧ x (Fin.last m)=1)).card =
      (univ.filter (fun x : Word (m+1) =>
        x 0=1 ∧ hammingDist x (fun _=>1)=q ∧ jumps x+1=(d-1)+(d-1))).card := by
    apply card_equiv (reverseWord (m+1))
    intro x
    simp only [mem_filter,mem_univ,true_and,reversal_jumps,reversal_distance_const]
    have he : reverseWord (m+1) x 0=x (Fin.last m) := by simp [reverseWord,Fin.rev_zero]
    rw [he]
    have hx := opposite_distance x
    dsimp [q]
    omega
  have hq : q-1=m+1-d := by dsimp [q]; omega
  have hp : d-1-1=d-2 := by omega
  rw [hq,hp,Nat.choose_self,one_mul] at H
  exact hrev.trans H

/-- The benchmark for deletion at k=2d-3 is an explicit binomial. -/
theorem constant_endpoint_binomial (m d : ℕ) (hd : 3≤d) (hm : d ≤ m+1) :
    outsideBall (m+3) (2*d-3) d (fun _=>0) =
      outsideBall (m+2) (2*d-3) d (fun _=>0) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>0) +
      (m+1-d).choose (d-2) := by
  rw [constant_endpoint_residual m d hd,constant_residual_count m d hd hm]

private theorem interior_comparison_of_residual {p q d : ℕ} (y : Sides p q)
    (hd : 3≤d) (hn : d ≤ (p+1)+(q+1))
    (hR : (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hY := interior_deletion_exact (k:=2*d-3) (d:=d) y (by omega) (by omega)
  have hr : 2*d-3-2=2*(d-1)-3 := by omega
  rw [hr] at hY
  let m := p+1+q
  have h₀ : m+1=(p+1)+(q+1) := by dsimp [m]; omega
  have h₁ : m+2=(p+1)+1+(q+1) := by dsimp [m]; omega
  have h₂ : m+3=(p+1)+2+(q+1) := by dsimp [m]; omega
  have hC := constant_endpoint_binomial m d hd (h₀.symm ▸ hn)
  rw [h₂,h₁,h₀] at hC
  omega

/-- At an interior pair, the full residual comparison holds when the
shortened center already has at least 4d-6 transitions. -/
theorem interior_high_comparison {p q d : ℕ} (y : Sides p q)
    (hd : 3≤d) (hn : d ≤ (p+1)+(q+1)) (hj : 4*d-6≤jumps (glue y)) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) :=
  interior_comparison_of_residual y hd hn (interior_residual_ge_benchmark y hd hj)

/-- A pair inside a zero run with both outside neighbors still zero
satisfies the deletion comparison at the smaller threshold 4d-8. -/
theorem interior_protected_comparison {p q d : ℕ} (y : Sides p q)
    (hd : 3≤d) (hn : d ≤ (p+1)+(q+1)) (hl : y.1 (Fin.last p) = 0) (hr : y.2 0 = 0)
    (hj : 4*d-8 ≤ jumps (glue y)) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) :=
  interior_comparison_of_residual y hd hn
    (interior_residual_protected_ge_benchmark y hd hl hr hj)

/-- The precise obstruction at one exterior word to iterating the
ordinary deletion inequality on the residual itself. -/
theorem naive_residual_recursion_local_failure :
    let a := some true
    let r (j e k d : ℕ) := lowResidual a a j e k d+boundaryResidual a a j e k d
    r (twoJump a a false false 4) 2 5 4 +
      r (twoJump a a false true 4) 3 5 4 +
      r (twoJump a a true false 4) 3 5 4 +
      r (twoJump a a true true 4) 4 5 4 <
    r (oneJump a a false 4) 2 5 4 +
      r (oneJump a a true 4) 3 5 4 + r 4 2 3 3 := by
  decide


end RunCounts.Deletion
end

section
namespace RunCounts.Deletion

/-- A constant lower bound on the gap of two binomial coefficients persists
as both upper arguments increase by the same amount. -/
private theorem choose_gap_lift (r a b t c : ℕ) (hab : b ≤ a)
    (h : b.choose r + c ≤ a.choose r) :
    (b+t).choose r + c ≤ (a+t).choose r := by
  by_cases hr : r = 0
  · subst r; simpa using h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  induction t with
  | zero => simpa using h
  | succ t ih =>
    change (b+t+1).choose (k+1) + c ≤ (a+t+1).choose (k+1)
    rw [Nat.choose_succ_succ' (b+t) k, Nat.choose_succ_succ' (a+t) k]
    have hm := Nat.choose_le_choose k (show b+t ≤ a+t by omega)
    simp only [Nat.succ_eq_add_one] at ih
    omega

/-- Radius layers r and r-1 pay the benchmark if no endpoint can be
in a bad error set. -/
theorem choose_pay_no_ends (M r : ℕ) (hr : 1 ≤ r) (hM : 4*r+2 ≤ M) :
    (M-r-2).choose r + (4*r).choose r ≤ M.choose r + M.choose (r-1) := by
  have hrec (a : ℕ) : (a+1).choose r = a.choose (r-1) + a.choose r := by
    simpa only [show r-1+1=r by omega] using Nat.choose_succ_succ' a (r-1)
  have hsmall : (3*r).choose r = 3*(3*r-1).choose (r-1) := by
    have hmul := Nat.add_one_mul_choose_eq (3*r-1) (r-1)
    have hA : 3*r-1+1 = 3*r := by omega
    have hB : r-1+1 = r := by omega
    rw [hA, hB] at hmul
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<r)
    calc
      _ = (3*r).choose r * r := by ring
      _ = (3*r)*(3*r-1).choose (r-1) := hmul.symm
      _ = _ := by ring
  have hm₁ := Nat.choose_le_choose (r-1) (show 3*r-1 ≤ 4*r by omega)
  have hm₂ := Nat.choose_le_choose (r-1) (show 3*r-1 ≤ 4*r+1 by omega)
  have hm₃ := Nat.choose_le_choose (r-1) (show 3*r-1 ≤ 4*r+2 by omega)
  have hbase : (3*r).choose r + (4*r).choose r ≤ (4*r+3).choose r := by
    have h0 := hrec (4*r)
    have h1 := hrec (4*r+1)
    have h2 := hrec (4*r+2)
    rw [show 4*r+1+1=4*r+2 by omega] at h1
    rw [show 4*r+2+1=4*r+3 by omega] at h2
    omega
  have hh := choose_gap_lift r (4*r+3) (3*r) (M-(4*r+2)) ((4*r).choose r)
    (by omega) hbase
  rw [show 3*r+(M-(4*r+2))=M-r-2 by omega,
      show 4*r+3+(M-(4*r+2))=M+1 by omega, hrec M] at hh
  omega

/-- For r ≥ 3 the radius r-1 layer at the shortest possible length
already covers the constant-center benchmark. -/
private theorem choose_boundary_pay (r : ℕ) (hr : 3 ≤ r) :
    (3*r-1).choose r ≤ (4*r+1).choose (r-1) := by
  have hpas (n low s : ℕ) :
      n.choose (s+1) + low*n.choose s ≤ (n+low).choose (s+1) := by
    induction low with
    | zero => simp
    | succ t ih =>
      change n.choose (s+1) + (t+1)*n.choose s ≤ (n+t+1).choose (s+1)
      rw [Nat.add_mul, Nat.one_mul, Nat.choose_succ_succ' (n+t) s]
      have hm := Nat.choose_le_choose s (show n≤n+t by omega)
      omega
  have h := hpas (3*r-2) (r+3) (r-2)
  rw [show r-2+1 = r-1 by omega, show (3*r-2)+(r+3)=4*r+1 by omega] at h
  have he := Nat.add_one_mul_choose_eq (3*r-2) (r-1)
  rw [show 3*r-2+1=3*r-1 by omega, show r-1+1=r by omega] at he
  have hf := Nat.choose_succ_right_eq (3*r-2) (r-2)
  rw [show r-2+1=r-1 by omega, show 3*r-2-(r-2)=2*r by omega] at hf
  let A := (3*r-2).choose (r-1)
  let B := (3*r-2).choose (r-2)
  change A+(r+3)*B ≤ _ at h
  change (3*r-1)*A = (3*r-1).choose r * r at he
  change A*(r-1)=B*(2*r) at hf
  have hc : 4*r ≤ (r+3)*(r-1) := by
    have h₁ := Nat.sub_add_cancel (show 1≤r by omega)
    nlinarith
  have hAB : 2*A ≤ (r+3)*B := by
    apply Nat.le_of_mul_le_mul_right (c:=r-1) _ (by omega)
    calc
      _ = (4*r)*B := by rw [Nat.mul_assoc, hf]; ring
      _ ≤ ((r+3)*(r-1))*B := Nat.mul_le_mul_right B hc
      _ = _ := by ring
  have hC : (3*r-1).choose r ≤ 3*A := by
    apply Nat.le_of_mul_le_mul_right (c:=r) _ (by omega)
    rw [← he, show 3*A*r=(3*r)*A by ring]
    exact Nat.mul_le_mul_right A (by omega)
  omega

/-- If at most one of the two endpoints changes, bad error sets cost at
most the two indicated binomial terms. -/
theorem choose_pay_one_end (M r : ℕ) (hr : 2 ≤ r) (hM : 4*r+1 ≤ M) :
    (M-r-2).choose r + ((4*r-1).choose r + 2*(4*r-1).choose (r-1)) ≤
      M.choose r + M.choose (r-1) := by
  have hrec (a : ℕ) : (a+1).choose r = a.choose (r-1) + a.choose r := by
    simpa only [show r-1+1=r by omega] using Nat.choose_succ_succ' a (r-1)
  have hrec' (a : ℕ) : (a+1).choose (r-1) = a.choose (r-2) + a.choose (r-1) := by
    simpa only [show r-2+1=r-1 by omega] using Nat.choose_succ_succ' a (r-2)
  have hbase : (3*r-1).choose r + ((4*r-1).choose r + 2*(4*r-1).choose (r-1)) ≤
      (4*r+2).choose r := by
    by_cases h2 : r = 2
    · subst r; decide
    have hh := choose_boundary_pay r (by omega)
    have h0 := hrec (4*r-1)
    have h0' := hrec' (4*r-1)
    have h1 := hrec (4*r)
    have h2 := hrec (4*r+1)
    rw [show 4*r-1+1=4*r by omega] at h0 h0'
    rw [show 4*r+1+1=4*r+2 by omega] at h2
    omega
  have hh := choose_gap_lift r (4*r+2) (3*r-1) (M-(4*r+1))
    ((4*r-1).choose r + 2*(4*r-1).choose (r-1)) (by omega) hbase
  rw [show 3*r-1+(M-(4*r+1))=M-r-2 by omega,
      show 4*r+2+(M-(4*r+1))=M+1 by omega, hrec M] at hh
  omega

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges RunCounts.ThreeShell

namespace RunCounts.Deletion

private def restrictedSphere {n : ℕ} (y : Word n) (r : ℕ) (T : Finset (Fin n)) :
    Finset (Word n) :=
  univ.filter (fun x => hammingDist x y = r ∧ ∀ i, x i ≠ y i → i ∈ T)

private theorem mem_restrictedSphere {n : ℕ} {y x : Word n} {r : ℕ}
    {T : Finset (Fin n)} :
    x ∈ restrictedSphere y r T ↔ hammingDist x y = r ∧ ∀ i, x i ≠ y i → i ∈ T := by
  simp [restrictedSphere]

private theorem restrictedSphere_card {n : ℕ} (y : Word n) (r : ℕ)
    (T : Finset (Fin n)) : (restrictedSphere y r T).card = T.card.choose r := by
  have hEq : restrictedSphere y r T =
      univ.filter (fun x => hammingDist x y = r ∧ ∀ i ∈ univ \ T, x i = y i) := by
    ext x
    simp only [mem_restrictedSphere, mem_filter, mem_univ, mem_sdiff, true_and]
    constructor
    · rintro ⟨hd, hT⟩
      exact ⟨hd, fun i hi => by by_contra h; exact hi (hT i h)⟩
    · rintro ⟨hd, hT⟩
      exact ⟨hd, fun i hi => by by_contra h; exact hi (hT i h)⟩
  have hcard := card_sdiff_of_subset (subset_univ T)
  rw [card_univ, Fintype.card_fin] at hcard
  rw [hEq, hamming_sphere_protected_choose, hcard, Nat.sub_sub_self]
  simpa using (card_le_card (subset_univ T))

private theorem restrictedSphere_inter {n : ℕ} (y : Word n) (r : ℕ)
    (A B : Finset (Fin n)) :
    restrictedSphere y r A ∩ restrictedSphere y r B = restrictedSphere y r (A ∩ B) := by
  ext x
  simp only [mem_inter, mem_restrictedSphere]
  constructor
  · rintro ⟨⟨hd, hA⟩, _, hB⟩
    exact ⟨hd, fun i h => ⟨hA i h, hB i h⟩⟩
  · rintro ⟨hd, h⟩
    exact ⟨⟨hd, fun i hi => (h i hi).1⟩, hd, fun i hi => (h i hi).2⟩

private theorem jumps_le_length_minus_one {m : ℕ} (y : Word (m+1)) : jumps y ≤ m := by
  have hs : internalCuts y ⊆ univ.erase 0 := by
    intro i hi
    rw [mem_erase]
    exact ⟨fun h => internalCuts_zero y (h ▸ hi), mem_univ _⟩
  have hc := card_le_card hs
  simpa [internalCuts_card] using hc

private theorem candidate_sites {m r : ℕ} (y : Word (m+1)) (hr : 1 ≤ r)
    (hy : 4*r ≤ jumps y) :
    ∃ T : Finset (Fin (m+1)), T.card = jumps y-1 ∧ 0 ∉ T ∧ Fin.last m ∉ T ∧
      ∀ x : Word (m+1), hammingDist x y = r → jumps x ≤ 2*r+1 →
      ∀ i, x i ≠ y i → i ≠ 0 → i ≠ Fin.last m → i ∈ T := by
  have hn : (internalCuts y).Nonempty := card_pos.mp (by rw [internalCuts_card]; omega)
  let top := (internalCuts y).max' hn
  have ht : top ∈ internalCuts y := max'_mem _ _
  refine ⟨(internalCuts y).erase top, ?_, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem ht, internalCuts_card]
  · exact fun h => internalCuts_zero y (mem_of_mem_erase h)
  · intro h
    obtain ⟨hne, hc⟩ := mem_erase.mp h
    exact hne (le_antisymm (le_max' _ _ hc) (Fin.le_last _))
  · intro x hd hj i hi h0 hlast
    have hpos : 0 < i.val := by
      by_contra h
      exact h0 (Fin.ext (by change i.val = 0; omega))
    have hlt : i.val < m := by
      by_contra h
      exact hlast (Fin.ext (by have := i.isLt; simp; omega))
    let prev : Fin m := ⟨i.val-1, by omega⟩
    let next : Fin m := ⟨i.val, hlt⟩
    have hp : prev.succ = i := Fin.ext (by simp [prev]; omega)
    have hq : next.castSucc = i := Fin.ext rfl
    have changing (j : Fin m) (he : x j.castSucc ≠ y j.castSucc ∨ x j.succ ≠ y j.succ) :
        y j.castSucc ≠ y j.succ := by
      intro hflat
      have hpen := HammingLocal.touched_flat_edge_penalty x y j hflat he
      omega
    have hip : i ∈ internalCuts y := hp ▸ (internalCuts_mem_succ y prev).mpr
      (changing prev (Or.inr (hp.symm ▸ hi)))
    have hin : next.succ ∈ internalCuts y := (internalCuts_mem_succ y next).mpr
      (changing next (Or.inl (hq.symm ▸ hi)))
    have hlt' : i < next.succ := by change i.val < i.val+1; omega
    exact mem_erase.mpr ⟨ne_of_lt (hlt'.trans_le (le_max' _ _ hin)), hip⟩

private theorem endpoint_cost {m : ℕ} (x y : Word (m+1)) :
    jumps y + (if x 0 ≠ y 0 then 1 else 0) +
      (if x (Fin.last m) ≠ y (Fin.last m) then 1 else 0) ≤
      jumps x + 2*hammingDist x y := by
  have h := HammingLocal.exact_transition_deficit x y
  change jumps y + (if x 0 ≠ y 0 then 1 else 0) +
    (if x (Fin.last m) ≠ y (Fin.last m) then 1 else 0) + 2*_ + 2*_ = _ at h
  omega

private def badShell {m : ℕ} (y : Word (m+1)) (r : ℕ) : Finset (Word (m+1)) :=
  (univ.filter (fun x => hammingDist x y = r)).filter (fun x => ¬ (2*r+1 < jumps x))

private theorem mem_badShell {m r : ℕ} {y x : Word (m+1)} :
    x ∈ badShell y r ↔ hammingDist x y = r ∧ jumps x ≤ 2*r+1 := by
  simp [badShell]

private theorem badShell_no_ends {m r : ℕ} (y : Word (m+1)) (hr : 1 ≤ r)
    (hy : jumps y = 4*r+1) : (badShell y r).card ≤ (4*r).choose r := by
  obtain ⟨T, hT, _, _, hsites⟩ := candidate_sites y hr (by omega)
  have hs : badShell y r ⊆ restrictedSphere y r T := by
    intro x hx
    obtain ⟨hd, hj⟩ := mem_badShell.mp hx
    have h := endpoint_cost x y
    have h0 : x 0 = y 0 := by
      by_contra he
      rw [if_pos he] at h
      omega
    have hlast : x (Fin.last m) = y (Fin.last m) := by
      by_contra he
      rw [if_pos he] at h
      omega
    refine mem_restrictedSphere.mpr ⟨hd, fun i hi => hsites x hd hj i hi ?_ ?_⟩
    · exact fun he => hi (he.symm ▸ h0)
    · exact fun he => hi (he.symm ▸ hlast)
  have hc := card_le_card hs
  rwa [restrictedSphere_card, hT, hy, Nat.add_sub_cancel] at hc

private theorem badShell_one_end {m r : ℕ} (y : Word (m+1)) (hr : 1 ≤ r)
    (hy : jumps y = 4*r) :
    (badShell y r).card ≤ (4*r-1).choose r + 2*(4*r-1).choose (r-1) := by
  obtain ⟨T, hT, hT0, hTlast, hsites⟩ := candidate_sites y hr hy.ge
  have h01 : (0 : Fin (m+1)) ≠ Fin.last m := by
    have hm := jumps_le_length_minus_one y
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  let A := insert (0 : Fin (m+1)) T
  let B := insert (Fin.last m) T
  have hab : A ∩ B = T := by
    ext i
    simp only [A, B, mem_inter, mem_insert]
    grind
  have hs : badShell y r ⊆ restrictedSphere y r A ∪ restrictedSphere y r B := by
    intro x hx
    obtain ⟨hd, hj⟩ := mem_badShell.mp hx
    have h := endpoint_cost x y
    by_cases h0 : x 0 = y 0
    · apply mem_union_right
      refine mem_restrictedSphere.mpr ⟨hd, fun i hi => ?_⟩
      by_cases hi' : i = Fin.last m
      · exact mem_insert.mpr (Or.inl hi')
      · exact mem_insert_of_mem (hsites x hd hj i hi (fun he => hi (he.symm ▸ h0)) hi')
    · have hlast : x (Fin.last m) = y (Fin.last m) := by
        by_contra he
        rw [if_pos h0, if_pos he] at h
        omega
      apply mem_union_left
      refine mem_restrictedSphere.mpr ⟨hd, fun i hi => ?_⟩
      by_cases hi' : i = 0
      · exact mem_insert.mpr (Or.inl hi')
      · exact mem_insert_of_mem (hsites x hd hj i hi hi' (fun he => hi (he.symm ▸ hlast)))
  have hc := card_le_card hs
  have hu := card_union_add_card_inter (restrictedSphere y r A) (restrictedSphere y r B)
  rw [restrictedSphere_inter, hab, restrictedSphere_card, restrictedSphere_card,
      restrictedSphere_card, hT, hy] at hu
  have hA : A.card = 4*r := by dsimp [A]; rw [card_insert_of_notMem hT0, hT, hy]; omega
  have hB : B.card = 4*r := by dsimp [B]; rw [card_insert_of_notMem hTlast, hT, hy]; omega
  rw [hA, hB] at hu
  have hPas := Nat.choose_succ_succ' (4*r-1) (r-1)
  rw [show 4*r-1+1 = 4*r by omega, show r-1+1 = r by omega] at hPas
  omega


/-- A flat edge lets each possible error site point toward that edge
along a distinct changing edge. -/
private theorem badShell_with_flat {m r : ℕ} (y : Word (m+1))
    (hy : 4*r ≤ jumps y) (hm : jumps y < m) :
    (badShell y r).card ≤ (jumps y).choose r := by
  have hf : ∃ j : Fin m, y j.castSucc = y j.succ := by
    by_contra! h
    have he : internalCuts y = univ.erase 0 := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [internalCuts_zero]
      · simp [internalCuts_mem_succ, h]
    have hc := congrArg Finset.card he
    simp [internalCuts_card] at hc
    omega
  obtain ⟨j, hj⟩ := hf
  let T := (univ : Finset (Fin (m+1))).filter (fun i =>
    ∀ t : Fin m, (i = t.castSucc ∨ i = t.succ) → y t.castSucc ≠ y t.succ)
  have hTmem {i : Fin (m+1)} : i ∈ T ↔
      ∀ t : Fin m, (i = t.castSucc ∨ i = t.succ) → y t.castSucc ≠ y t.succ := by
    simp [T]
  let dest (i : Fin (m+1)) : Fin (m+1) :=
    if h : i.val ≤ j.val then (⟨i.val, h.trans_lt j.isLt⟩ : Fin m).succ else i
  have hmT : ∀ i ∈ T, dest i ∈ internalCuts y := by
    intro i hi
    rw [hTmem] at hi
    unfold dest
    split
    next h =>
      let t : Fin m := ⟨i.val, h.trans_lt j.isLt⟩
      exact (internalCuts_mem_succ y t).mpr (hi t (Or.inl (Fin.ext rfl)))
    next h =>
      let t : Fin m := ⟨i.val-1, by have := i.isLt; omega⟩
      have ht : t.succ = i := by
        apply Fin.ext
        change i.val-1+1 = i.val
        omega
      rw [← ht, internalCuts_mem_succ]
      exact hi t (Or.inr ht.symm)
  have inj : Set.InjOn dest (↑T) := by
    intro i hi k hk hh
    have hsplit {a : Fin (m+1)} (ha : a ∈ T) : a.val < j.val ∨ j.val+1 < a.val := by
      have ha' := hTmem.mp ha j
      have hf₁ : a.val ≠ j.val := fun he => ha' (Or.inl (Fin.ext he)) hj
      have hf₂ : a.val ≠ j.val+1 := fun he => ha' (Or.inr (Fin.ext he)) hj
      omega
    have hi' := hsplit (show i ∈ T from hi)
    have hk' := hsplit (show k ∈ T from hk)
    apply Fin.ext
    have hv := congrArg Fin.val hh
    dsimp only [dest] at hv
    split at hv <;> split at hv
    all_goals
      try simp only [Fin.val_succ] at hv
      omega
  have hTc := Finset.card_le_card_of_injOn dest hmT inj
  rw [internalCuts_card] at hTc
  have hs : badShell y r ⊆ restrictedSphere y r T := by
    intro x hx
    obtain ⟨hd,hjump⟩ := mem_badShell.mp hx
    refine mem_restrictedSphere.mpr ⟨hd, fun i hi => hTmem.mpr ?_⟩
    intro t ht hf
    have he : x t.castSucc ≠ y t.castSucc ∨ x t.succ ≠ y t.succ := by
      rcases ht with ht|ht
      · exact Or.inl (ht ▸ hi)
      · exact Or.inr (ht ▸ hi)
    have h := HammingLocal.touched_flat_edge_penalty x y t hf he
    omega
  exact (card_le_card hs).trans (by rw [restrictedSphere_card]; exact Nat.choose_le_choose _ hTc)

private theorem badShell_empty {m r : ℕ} (y : Word (m+1))
    (hy : 4*r+2 ≤ jumps y) : badShell y r = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hd,hj⟩ := mem_badShell.mp hx
  have h := transition_distance_bound x y
  omega

/-- The last two radius layers pay the constant-center benchmark uniformly
in the local insertion neighbors, including at the two transition thresholds
where some words in the outer layer can fail the cutoff. -/
theorem high_count_deletion_benchmark {m r : ℕ} (y : Word (m+1)) (hr : 1 ≤ r)
    (hy : 4*r+1 ≤ jumps y ∨ ((2 ≤ r ∨ 4*r < m) ∧ 4*r ≤ jumps y)) :
    ((m+1)-r-2).choose r ≤
      (univ.filter (fun x : Word (m+1) =>
        hammingDist x y ≤ r ∧ 2*r+1 < jumps x)).card := by
  have hy₀ : 4*r ≤ jumps y := hy.elim (fun h => by omega) And.right
  have hm := jumps_le_length_minus_one y
  let A := univ.filter (fun x : Word (m+1) => hammingDist x y = r)
  let W := A.filter (fun x => 2*r+1 < jumps x)
  let L := univ.filter (fun x : Word (m+1) => hammingDist x y = r-1)
  let G := univ.filter (fun x : Word (m+1) =>
    hammingDist x y ≤ r ∧ 2*r+1 < jumps x)
  have hA : A.card = (m+1).choose r := hamming_sphere_choose y r
  have hL : L.card = (m+1).choose (r-1) := hamming_sphere_choose y (r-1)
  have hcover : W.card + (badShell y r).card = A.card :=
    card_filter_add_card_filter_not (s:=A) (fun x => 2*r+1 < jumps x)
  have hdisj : Disjoint L W := by
    apply disjoint_left.mpr
    intro x hx hw
    simp only [L, mem_filter, mem_univ, true_and] at hx
    simp only [W, A, mem_filter, mem_univ, true_and] at hw
    omega
  have hsubset : L ∪ W ⊆ G := by
    intro x hx
    rw [mem_union] at hx
    simp only [G, mem_filter, mem_univ, true_and]
    rcases hx with hx | hx
    · simp only [L, mem_filter, mem_univ, true_and] at hx
      have hj := transition_distance_bound x y
      omega
    · simp only [W, A, mem_filter, mem_univ, true_and] at hx
      exact ⟨hx.1.le, hx.2⟩
  have hgood := card_le_card hsubset
  rw [card_union_of_disjoint hdisj, hL] at hgood
  change _ ≤ G.card
  rcases lt_trichotomy (jumps y) (4*r+1) with hsmall | heq | hlarge
  · have hEq : jumps y = 4*r := by omega
    by_cases hflat : jumps y < m
    · have hbad := badShell_with_flat y hy₀ hflat
      rw [hEq] at hbad
      have hpay := choose_pay_no_ends (m+1) r hr (by omega)
      omega
    · have hr₂ : 2 ≤ r := by omega
      have hbad := badShell_one_end y hr hEq
      have hpay := choose_pay_one_end (m+1) r hr₂ (by omega)
      omega
  · have hbad := badShell_no_ends y hr heq
    have hpay := choose_pay_no_ends (m+1) r hr (by omega)
    omega
  · have he := badShell_empty y (by omega : 4*r+2 ≤ jumps y)
    rw [he, card_empty, add_zero] at hcover
    have hpay := Nat.choose_le_choose r (show (m+1)-r-2 ≤ m+1 by omega)
    omega

/-- A low-residual lower bound two transitions below the all-words bound
whenever the radius and length avoid the exceptional short center. -/
theorem low_residual_high_benchmark {m d : ℕ} (y : Word (m+1))
    (left right : Word (m+1) → Option Bool) (hd : 3 ≤ d)
    (hj : 4*d-7 ≤ jumps y ∨ ((4 ≤ d ∨ 4*d-8 < m) ∧ 4*d-8 ≤ jumps y)) :
    ((m+1)-d).choose (d-2) ≤
      ∑ x : Word (m+1),
        lowResidual (left x) (right x) (jumps x) (hammingDist x y) (2*d-3) d := by
  let G := univ.filter (fun x : Word (m+1) =>
    hammingDist x y ≤ d-2 ∧ 2*d-3 < jumps x)
  have h := high_count_deletion_benchmark (r:=d-2) y (by omega) (by omega)
  rw [show (m+1)-(d-2)-2 = (m+1)-d by omega,
      show 2*(d-2)+1 = 2*d-3 by omega] at h
  refine h.trans ?_
  change G.card ≤ _
  unfold G
  rw [card_filter]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · have he : hammingDist x y+2 ≤ d := by have := hx.1; omega
    have hk : 2*d-3 < oneJump (left x) (right x) true (jumps x) := by
      unfold oneJump
      have := hx.2
      omega
    simp [lowResidual, indicator, he, hk]
  · exact Nat.zero_le _

/-- The length assumption of R5.H1 makes the lower transition threshold
available even in the smallest radius case d = 3. -/
theorem low_residual_R5_H1_threshold {m d : ℕ} (y : Word (m+1))
    (left right : Word (m+1) → Option Bool) (hd : 3 ≤ d) (hm : 2*d < m+1)
    (hj : 4*d-8 ≤ jumps y) :
    ((m+1)-d).choose (d-2) ≤
      ∑ x : Word (m+1),
        lowResidual (left x) (right x) (jumps x) (hammingDist x y) (2*d-3) d := by
  refine low_residual_high_benchmark y left right hd (Or.inr ⟨?_, hj⟩)
  omega

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

/-- Changing edges are identified by their left index. -/
private def changeEdges {m : ℕ} (y : Word (m+1)) : Finset (Fin m) :=
  univ.filter (fun i => y i.castSucc ≠ y i.succ)

theorem changeEdges_card {m : ℕ} (y : Word (m+1)) :
    (changeEdges y).card = jumps y := by
  rw [changeEdges,card_filter,adjacent_sum]

private def leftChanges {m : ℕ} (y : Word (m+1)) : Finset (Fin (m+1)) :=
  (changeEdges y).map (Fin.succEmb m)

private def rightChanges {m : ℕ} (y : Word (m+1)) : Finset (Fin (m+1)) :=
  (changeEdges y).map (Fin.castSuccEmb (n:=m))

theorem mem_leftChanges {m : ℕ} (y : Word (m+1)) (i : Fin m) :
    i.succ ∈ leftChanges y ↔ y i.castSucc ≠ y i.succ := by
  simp [leftChanges,changeEdges]

theorem mem_rightChanges {m : ℕ} (y : Word (m+1)) (i : Fin m) :
    i.castSucc ∈ rightChanges y ↔ y i.castSucc ≠ y i.succ := by
  simp [rightChanges,changeEdges]

theorem zero_not_leftChanges {m : ℕ} (y : Word (m+1)) : 0 ∉ leftChanges y := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  have he := congrArg Fin.val hi
  change i.val+1=0 at he
  omega

theorem last_not_rightChanges {m : ℕ} (y : Word (m+1)) :
    Fin.last m ∉ rightChanges y := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  have he := congrArg Fin.val hi
  change i.val=m at he
  omega

private def twoChangeSites {m : ℕ} (y : Word (m+1)) : Finset (Fin (m+1)) :=
  leftChanges y ∩ rightChanges y

private def singleChangeSites {m : ℕ} (y : Word (m+1)) : Finset (Fin (m+1)) :=
  (leftChanges y \ rightChanges y) ∪ (rightChanges y \ leftChanges y)

private def endChangeSites {m : ℕ} (y : Word (m+1)) : Finset (Fin (m+1)) :=
  (singleChangeSites y) ∩ {0, Fin.last m}

private def mixedSites {m : ℕ} (y : Word (m+1)) : Finset (Fin (m+1)) :=
  (singleChangeSites y) \ {0, Fin.last m}

private def doubleMixedFlats {m : ℕ} (y : Word (m+1)) : Finset (Fin m) :=
  univ.filter (fun i => y i.castSucc = y i.succ ∧
    i.castSucc ∈ mixedSites y ∧ i.succ ∈ mixedSites y)

private theorem sdiff_change_card {m : ℕ} (y : Word (m+1)) :
    ((leftChanges y) \ rightChanges y).card =
      jumps y-(twoChangeSites y).card := by
  have h := card_sdiff_add_card_inter (leftChanges y) (rightChanges y)
  have hL : (leftChanges y).card = jumps y := by simp [leftChanges,changeEdges_card]
  have hT : (leftChanges y ∩ rightChanges y).card = (twoChangeSites y).card := rfl
  omega

/-- A maximal changing edge cannot have another changing edge to its right. -/
private theorem left_max_not_right {m : ℕ} (y : Word (m+1))
    (hn : (leftChanges y).Nonempty) :
    (leftChanges y).max' hn ∉ rightChanges y := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_map.mp h
  have hC := (mem_filter.mp hi).2
  have hNext := (mem_leftChanges y i).mpr hC
  have hle := le_max' _ _ hNext
  have he' := congrArg Fin.val he
  change i.val = ((leftChanges y).max' hn).val at he'
  change i.val+1 ≤ ((leftChanges y).max' hn).val at hle
  omega

theorem component_parameters {m : ℕ} (y : Word (m+1)) (hy : 0 < jumps y) :
    let b := (twoChangeSites y).card
    let c := jumps y-b
    let E := (endChangeSites y).card
    let s := (mixedSites y).card
    let p := (doubleMixedFlats y).card
    1 ≤ c ∧ b+c = jumps y ∧ E ≤ 2 ∧ s+E = 2*c ∧
      p ≤ c-1 ∧ jumps y+c ≤ m+1 := by
  dsimp only
  let A := leftChanges y
  let B := rightChanges y
  let b := (twoChangeSites y).card
  let c := jumps y-b
  let E := (endChangeSites y).card
  let s := (mixedSites y).card
  let p := (doubleMixedFlats y).card
  have hA : A.card = jumps y := by simp [A,leftChanges,changeEdges_card]
  have hB : B.card = jumps y := by simp [B,rightChanges,changeEdges_card]
  have ht : (A∩B).card=b := rfl
  have hTle : b ≤ jumps y := by rw [← ht,← hA]; exact card_le_card inter_subset_left
  have hdiffA : (A\B).card=c := sdiff_change_card y
  have hdiffB : (B\A).card=c := by
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm B A, ht] at h
    omega
  have hE : E ≤ 2 := by
    have hs : endChangeSites y ⊆ {0, Fin.last m} := inter_subset_right
    have h := card_insert_le (0 : Fin (m+1)) ({Fin.last m} : Finset (Fin (m+1)))
    rw [card_singleton] at h
    exact (card_le_card hs).trans h
  have hSingle : (singleChangeSites y).card = 2*c := by
    have hdis : Disjoint (A\B) (B\A) := by
      rw [disjoint_left]
      intro i ha hb
      exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    change ((A\B) ∪ (B\A)).card = 2*c
    rw [card_union_of_disjoint hdis, hdiffA, hdiffB]
    omega
  have hsplit : s+E=2*c := by
    change ((singleChangeSites y)\{0, Fin.last m}).card +
      ((singleChangeSites y)∩{0,Fin.last m}).card = _
    rw [card_sdiff_add_card_inter, hSingle]
  have hn : A.Nonempty := card_pos.mp (by rw [hA]; omega)
  let top := A.max' hn
  have htop : top ∈ A\B := mem_sdiff.mpr
    ⟨max'_mem _ _,left_max_not_right y hn⟩
  have hpos : 1≤c := by
    have h' := card_pos.mpr ⟨top,htop⟩
    rw [hdiffA] at h'
    omega
  have hp : p ≤ c-1 := by
    have hmap : ∀ i ∈ doubleMixedFlats y, i.castSucc ∈ (A\B).erase top := by
      intro i hi
      obtain ⟨hf, hl, hr⟩ := (mem_filter.mp hi).2
      have hR : i.castSucc ∉ B := fun h => (mem_rightChanges y i).mp h hf
      have hL : i.succ ∉ A := fun h => (mem_leftChanges y i).mp h hf
      have hl' : i.castSucc ∈ A\B := by
        have h := (mem_sdiff.mp hl).1
        rcases mem_union.mp h with h | h
        · exact h
        · exact (hR (mem_sdiff.mp h).1).elim
      have hr' : i.succ ∈ B\A := by
        have h := (mem_sdiff.mp hr).1
        rcases mem_union.mp h with h | h
        · exact (hL (mem_sdiff.mp h).1).elim
        · exact h
      obtain ⟨j,hj,he⟩ := mem_map.mp (mem_sdiff.mp hr').1
      have hNext := (mem_leftChanges y j).mpr (mem_filter.mp hj).2
      have hle := le_max' _ _ hNext
      have hv := congrArg Fin.val he
      change j.val = i.val+1 at hv
      change j.val+1 ≤ top.val at hle
      apply mem_erase.mpr
      refine ⟨?_,hl'⟩
      intro h
      have hh := congrArg Fin.val h
      change i.val=top.val at hh
      omega
    have hi := card_le_card_of_injOn Fin.castSucc hmap
      (fun _ _ _ _ h => Fin.ext (congrArg (fun i : Fin (m+1) => i.val) h))
    rw [card_erase_of_mem htop,hdiffA] at hi
    exact hi
  have hlength : jumps y+c ≤ m+1 := by
    have h := card_union_add_card_inter A B
    have hle := card_le_card (subset_univ (A∪B))
    rw [card_univ,Fintype.card_fin] at hle
    omega
  exact ⟨hpos,by omega,hE,hsplit,hp,hlength⟩

end RunCounts.Deletion
end

section
open OMA.S_mo_491521

namespace RunCounts.Deletion

/-- With deficit two, an exceptional word can flip both ends of the
unique touched flat edge. -/
theorem bad_shell_can_flip_both_flat_ends :
    ∃ (y x : Fin 9 → Fin 2) (i : Fin 8),
      jumps y = 7 ∧ jumps x = 5 ∧ hammingDist x y = 2 ∧
      y i.castSucc = y i.succ ∧ x i.castSucc ≠ y i.castSucc ∧ x i.succ ≠ y i.succ := by
  refine ⟨![0,1,0,1,1,0,1,0,1],![0,1,0,0,0,0,1,0,1],3,?_⟩
  decide +kernel

/-- A correction of the one-edge case. Endpoints cannot be flipped if
a flat edge is touched, but either or both vertices of that edge may flip. -/
theorem near_outer_shell_touched_flat {m r : ℕ} (x y : Fin (m+1) → Fin 2)
    (hr : 1 ≤ r) (hy : jumps y = 4*r-1) (hx : jumps x ≤ 2*r+1)
    (hd : hammingDist x y = r) (a : Fin m) (ha : y a.castSucc = y a.succ)
    (ht : x a.castSucc ≠ y a.castSucc ∨ x a.succ ≠ y a.succ) :
    (x 0 = y 0 ∧ x (Fin.last m) = y (Fin.last m)) ∧
    ∀ b : Fin m, y b.castSucc = y b.succ →
      x b.castSucc ≠ y b.castSucc ∨ x b.succ ≠ y b.succ → b = a := by
  constructor
  · by_contra h
    have he : x 0 ≠ y 0 ∨ x (Fin.last m) ≠ y (Fin.last m) := by
      exact not_and_or.mp h
    have hpen := HammingLocal.touched_flat_endpoint_penalty x y a ha ht he
    omega
  · intro b hb ht'
    by_contra hne
    have hpen := HammingLocal.two_touched_flats_penalty x y b a hne hb ha ht' ht
    omega

end RunCounts.Deletion
end

section
open Finset

namespace RunCounts.Deletion

private theorem pascal (n k : ℕ) (hk : 1 ≤ k) :
    (n+1).choose k = n.choose (k-1) + n.choose k := by
  simpa only [show k-1+1=k by omega] using Nat.choose_succ_succ' n (k-1)

theorem choose_growth (b t k : ℕ) (hk : 1 ≤ k) :
    b.choose k + t*b.choose (k-1) ≤ (b+t).choose k := by
  induction t with
  | zero => simp
  | succ t ih =>
    change b.choose k + (t+1)*b.choose (k-1) ≤ (b+t+1).choose k
    rw [pascal _ k hk, Nat.add_mul, Nat.one_mul]
    have h := Nat.choose_le_choose (k-1) (show b ≤ b+t by omega)
    omega

private theorem choose_gap_translate (r a b t cost : ℕ) (hr : 1 ≤ r)
    (hab : b ≤ a) (hg : b.choose r + cost ≤ a.choose r) :
    (b+t).choose r + cost ≤ (a+t).choose r := by
  induction t with
  | zero => simpa using hg
  | succ t ih =>
    change (b+t+1).choose r + cost ≤ (a+t+1).choose r
    rw [pascal _ r hr, pascal _ r hr]
    have h := Nat.choose_le_choose (r-1) (show b+t ≤ a+t by omega)
    omega

/-- Three terms in Vandermonde, enough for the component bound. -/
private theorem three_terms (b c k : ℕ) (hk : 2 ≤ k) :
    b.choose k + c*b.choose (k-1) + c.choose 2 * b.choose (k-2) ≤
      (b+c).choose k := by
  let t : Finset (ℕ × ℕ) := {(k,0),(k-1,1),(k-2,2)}
  have ht : t ⊆ antidiagonal k := by
    intro x hx
    simp only [t, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [HasAntidiagonal.mem_antidiagonal] <;> omega
  rw [Nat.add_choose_eq]
  have h := sum_le_sum_of_subset_of_nonneg ht
    (fun i _ _ => Nat.zero_le (b.choose i.1 * c.choose i.2))
  have h01 : (k,0) ≠ (k-1,1) := by simp
  have h02 : (k,0) ≠ (k-2,2) := by simp
  have h12 : (k-1,1) ≠ (k-2,2) := by simp
  simpa [t, h01, h02, h12, Nat.mul_comm, Nat.add_assoc] using h

private theorem one_component_pay (M r : ℕ) (hr : 2 ≤ r) (hM : 4*r ≤ M) :
    (M-r-2).choose r + (4*r).choose r ≤ M.choose r + M.choose (r-1) := by
  have hbase : (3*r-2).choose r ≤ (4*r).choose (r-1) := by
    by_cases hr2 : r=2
    · subst r
      decide
    let a := 3*r-3
    let A := a.choose (r-1)
    let B := a.choose (r-2)
    have h := choose_growth a (r+3) (r-1) (by omega)
    change A+(r+3)*a.choose (r-1-1) ≤ (a+(r+3)).choose (r-1) at h
    rw [show r-1-1=r-2 by omega, show a+(r+3)=4*r by dsimp [a]; omega] at h
    have he := Nat.add_one_mul_choose_eq a (r-1)
    rw [show a+1=3*r-2 by dsimp [a]; omega, show r-1+1=r by omega] at he
    have hf := Nat.choose_succ_right_eq a (r-2)
    rw [show r-2+1=r-1 by omega, show a-(r-2)=2*r-1 by dsimp [a]; omega] at hf
    change (3*r-2)*A = (3*r-2).choose r*r at he
    change A*(r-1) = B*(2*r-1) at hf
    have h1 : 2*A ≤ (r+3)*B := by
      apply Nat.le_of_mul_le_mul_right (c:=r-1) _ (by omega)
      calc
        _ = (2*(2*r-1))*B := by rw [Nat.mul_assoc,hf]; ring
        _ ≤ ((r+3)*(r-1))*B := by
          apply Nat.mul_le_mul_right
          have hr3 : 3 ≤ r := by omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr3
          have h₁ : r-1 = t+2 := by omega
          have h₂ : 2*r-1 = 2*t+5 := by omega
          rw [h₁,h₂,ht]
          nlinarith
        _ = _ := by ring
    have h2 : (3*r-2).choose r ≤ 3*A := by
      apply Nat.le_of_mul_le_mul_right (c:=r) _ (by omega)
      rw [← he, show 3*A*r=(3*r)*A by ring]
      exact Nat.mul_le_mul_right A (by omega)
    change A+(r+3)*B ≤ _ at h
    omega
  have hb := pascal (4*r) r (by omega)
  have hh := choose_gap_translate r (4*r+1) (3*r-2) (M-4*r) ((4*r).choose r)
    (by omega) (by omega) (by omega)
  rw [show 3*r-2+(M-4*r)=M-r-2 by omega,
    show 4*r+1+(M-4*r)=M+1 by omega, pascal M r (by omega)] at hh
  omega

private theorem component_ratio (r c : ℕ) (hr : 5 ≤ r) (hc : 2 ≤ c)
    (hcr : c ≤ 4*r-1) :
    c*(4*r-1-c).choose (r-1) ≤ 2*(4*r-1).choose (r-1) := by
  let b := 4*r-1-c
  let A := b.choose (r-1)
  let B := b.choose (r-2)
  let D := b.choose (r-3)
  by_cases hsmall : b < r-1
  · have h : A=0 := Nat.choose_eq_zero_of_lt hsmall
    change c*A ≤ _
    simp [h]
  have hA : A ≤ 4*B := by
    have h := Nat.choose_succ_right_eq b (r-2)
    rw [show r-2+1=r-1 by omega] at h
    change A*(r-1)=B*(b-(r-2)) at h
    apply Nat.le_of_mul_le_mul_right (c:=r-1) _ (by omega)
    rw [h,show 4*B*(r-1)=B*(4*(r-1)) by ring]
    apply Nat.mul_le_mul_left
    dsimp [b]
    omega
  have hB : B ≤ 5*D := by
    have h := Nat.choose_succ_right_eq b (r-3)
    rw [show r-3+1=r-2 by omega] at h
    change B*(r-2)=D*(b-(r-3)) at h
    apply Nat.le_of_mul_le_mul_right (c:=r-2) _ (by omega)
    rw [h,show 5*D*(r-2)=D*(5*(r-2)) by ring]
    apply Nat.mul_le_mul_left
    dsimp [b]
    omega
  have hD : A ≤ 20*D := by omega
  have hthree := three_terms b c (r-1) (by omega)
  rw [show r-1-1=r-2 by omega,show r-1-2=r-3 by omega,
      show b+c=4*r-1 by dsimp [b]; omega] at hthree
  change A+c*B+c.choose 2 * D ≤ _ at hthree
  have hcB := Nat.mul_le_mul_left (5*c) hA
  have hcD := Nat.mul_le_mul_left (c.choose 2) hD
  have hlinear : 20*(c*B)=5*c*(4*B) := by ring
  have hquad : 20*(c.choose 2 * D)=c.choose 2*(20*D) := by ring
  have hin := Nat.choose_succ_right_eq c 1
  simp only [Nat.choose_one_right] at hin
  change c.choose 2 * 2 = c*(c-1) at hin
  have hcsub : c-1+1=c := by omega
  have hpoly : 20*c ≤ 2*(20+5*c+c.choose 2) := by
    by_cases h5 : c ≤ 5
    · interval_cases c <;> decide
    · have hsq : 0 ≤ (c-6)*(c-6) := Nat.zero_le _
      have hcancel : c-6+6=c := by omega
      nlinarith
  have hp := Nat.mul_le_mul_right A hpoly
  have hscale := Nat.mul_le_mul_left 40 hthree
  change c*A ≤ _
  apply Nat.le_of_mul_le_mul_left (c:=20) _ (by decide)
  nlinarith only [hcB,hcD,hlinear,hquad,hp,hscale]

/-- Include supports that flip both ends of a single flat edge. -/
private theorem compare_component_cost (r c : ℕ) (hr : 2 ≤ r) (hc : 2 ≤ c)
    (hcr : c ≤ 4*r-1) :
    (4*r-1-c+2).choose r + 2*(c-1)*(4*r-1-c).choose (r-1) +
        (c-1)*(4*r-1-c).choose (r-2) ≤
      (4*r-1).choose r+2*(4*r-1).choose (r-1) := by
  let b := 4*r-1-c
  let A := b.choose (r-1)
  let B := b.choose (r-2)
  have H : A+B ≤ (b+2).choose (r-1) := by
    have hp := pascal b (r-1) (by omega)
    rw [show r-1-1=r-2 by omega] at hp
    change (b+1).choose (r-1) = B+A at hp
    have hm := Nat.choose_le_choose (r-1) (show b+1 ≤ b+2 by omega)
    omega
  by_cases h2 : c=2
  · have hb : b+2=4*r-1 := by dsimp [b]; omega
    change (b+2).choose r + 2*(c-1)*A + (c-1)*B ≤ _
    rw [h2, hb]
    rw [hb] at H
    omega
  by_cases hr5 : 5 ≤ r
  · have hr3 : 3 ≤ r := by omega
    have H₂ : A+2*B ≤ (b+2).choose (r-1) := by
      have hp := pascal (b+1) (r-1) (by omega)
      rw [show r-1-1=r-2 by omega,show b+1+1=b+2 by omega] at hp
      have hp₁ := pascal b (r-1) (by omega)
      rw [show r-1-1=r-2 by omega] at hp₁
      have hm := Nat.choose_le_choose (r-2) (show b ≤ b+1 by omega)
      change (b+1).choose (r-1) = B+A at hp₁
      change B ≤ _ at hm
      omega
    have h1 := choose_growth (b+2) (c-2) r (by omega)
    rw [show b+2+(c-2)=4*r-1 by dsimp [b]; omega] at h1
    have hB := Nat.mul_le_mul_right B (show c-1 ≤ 2*(c-2) by omega)
    have h2' := Nat.mul_le_mul_left (c-2) H₂
    rw [Nat.mul_add, show (c-2)*(2*B)=2*(c-2)*B by ring] at h2'
    have h3 := component_ratio r c hr5 hc hcr
    change c*A ≤ _ at h3
    change (b+2).choose r + 2*(c-1)*A + (c-1)*B ≤ _
    rw [show 2*(c-1)=(c-2)+c by omega,Nat.add_mul]
    omega
  · interval_cases r <;> interval_cases c <;> decide

/-- The last two distance layers absorb the supports of the exceptional
words when the transition deficit is at most two. -/
theorem choose_pay_components (M r c : ℕ) (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hcr : c ≤ 4*r-1) (hM : 4*r-1+c ≤ M) :
    (M-r-2).choose r + ((4*r-1-c+2).choose r +
      2*(c-1)*(4*r-1-c).choose (r-1) + (c-1)*(4*r-1-c).choose (r-2)) ≤
      M.choose r+M.choose (r-1) := by
  by_cases hc1 : c=1
  · subst c
    simpa only [Nat.sub_self, mul_zero, zero_mul, add_zero,
      show 4*r-1-1+2=4*r by omega] using one_component_pay M r hr (by omega)
  have h := compare_component_cost r c hr (by omega) hcr
  have hOld := choose_pay_one_end M r hr (by omega)
  omega

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

private def errors {n : ℕ} (x y : Word n) : Finset (Fin n) :=
  univ.filter (fun i => x i ≠ y i)

private theorem mem_errors {n : ℕ} {x y : Word n} {i : Fin n} :
    i ∈ errors x y ↔ x i ≠ y i := by simp [errors]

private def marked {n : ℕ} (y : Word n) (r : ℕ) (T Q : Finset (Fin n)) :
    Finset (Word n) :=
  univ.filter (fun x => hammingDist x y = r ∧ Q ⊆ errors x y ∧ errors x y ⊆ T ∪ Q)

private theorem mem_marked {n r : ℕ} {x y : Word n} {T Q : Finset (Fin n)} :
    x ∈ marked y r T Q ↔ hammingDist x y = r ∧ Q ⊆ errors x y ∧ errors x y ⊆ T ∪ Q := by
  simp [marked]

/-- Count subsets of the freely chosen support after removing the
mandatory coordinates. -/
private theorem marked_card_le {n : ℕ} (y : Word n) (r : ℕ) (T Q : Finset (Fin n))
    : (marked y r T Q).card ≤ T.card.choose (r-Q.card) := by
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun x => errors x y \ Q)
  · intro x hx
    obtain ⟨hd,hq,hs⟩ := mem_marked.mp hx
    change errors x y \ Q ∈ T.powersetCard (r-Q.card)
    rw [mem_powersetCard]
    refine ⟨?_,?_⟩
    · intro i hi
      rcases mem_union.mp (hs (mem_sdiff.mp hi).1) with h | h
      · exact h
      · exact ((mem_sdiff.mp hi).2 h).elim
    · rw [card_sdiff_of_subset hq]
      exact congrArg (fun z => z - Q.card) hd
  · intro x hx z hz he
    change errors x y \ Q = errors z y \ Q at he
    have hxQ := (mem_marked.mp hx).2.1
    have hzQ := (mem_marked.mp hz).2.1
    have hs : errors x y = errors z y := by
      ext i
      by_cases hi : i ∈ Q
      · exact iff_of_true (hxQ hi) (hzQ hi)
      · have hh : i ∈ errors x y \ Q ↔ i ∈ errors z y \ Q := by rw [he]
        simpa [mem_sdiff,hi] using hh
    funext i
    have hi : x i ≠ y i ↔ z i ≠ y i := by
      rw [← mem_errors, ← mem_errors, hs]
    generalize x i = a at *
    generalize z i = b at *
    generalize y i = c at *
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem edge_incidence {m : ℕ} {i : Fin (m+1)} (h0 : i ≠ 0)
    (hM : i ≠ Fin.last m) :
    ∃ a b : Fin m, a.succ = i ∧ b.castSucc = i ∧ a ≠ b := by
  have hpos : 0 < i.val := by
    by_contra h
    exact h0 (Fin.ext (by change i.val=0; omega))
  have hlt : i.val < m := by
    by_contra h
    exact hM (Fin.ext (by change i.val=m; have := i.isLt; omega))
  refine ⟨⟨i.val-1,by omega⟩,⟨i.val,hlt⟩,Fin.ext (by change i.val-1+1=i.val; omega),
    Fin.ext rfl,?_⟩
  intro h
  have hh := congrArg Fin.val h
  change i.val-1=i.val at hh
  omega

private def touches {m : ℕ} (x y : Word (m+1)) (a : Fin m) : Prop :=
  x a.castSucc ≠ y a.castSucc ∨ x a.succ ≠ y a.succ

private theorem no_flat_site {m : ℕ} (y : Word (m+1)) (hm : 0 < m) (i : Fin (m+1))
    (H : ∀ a : Fin m, (i = a.castSucc ∨ i = a.succ) → y a.castSucc ≠ y a.succ) :
    i ∈ twoChangeSites y ∪ endChangeSites y := by
  by_cases h0 : i = 0
  · subst i
    let a : Fin m := ⟨0,hm⟩
    have hi : a.castSucc = 0 := Fin.ext rfl
    have hh := (mem_rightChanges y a).mpr (H a (Or.inl hi.symm))
    rw [hi] at hh
    apply mem_union_right
    exact mem_inter.mpr ⟨mem_union_right _ (mem_sdiff.mpr ⟨hh,zero_not_leftChanges y⟩),
      mem_insert_self _ _⟩
  by_cases hlast : i = Fin.last m
  · subst i
    let a : Fin m := ⟨m-1,by omega⟩
    have hi : a.succ = Fin.last m := Fin.ext (by change m-1+1=m; omega)
    have hh := (mem_leftChanges y a).mpr (H a (Or.inr hi.symm))
    rw [hi] at hh
    apply mem_union_right
    exact mem_inter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨hh,last_not_rightChanges y⟩),
      mem_insert_of_mem (mem_singleton_self _)⟩
  obtain ⟨a,b,ha,hb,_⟩ := edge_incidence h0 hlast
  apply mem_union_left
  exact mem_inter.mpr ⟨ha ▸ (mem_leftChanges y a).mpr (H a (Or.inr ha.symm)),
    hb ▸ (mem_rightChanges y b).mpr (H b (Or.inl hb.symm))⟩

private theorem changed_site_outside_two {m : ℕ} (x y : Word (m+1))
    (a : Fin m) (hs : ∀ q : Fin m, y q.castSucc = y q.succ → touches x y q → q = a)
    (i : Fin (m+1)) (hi : x i ≠ y i) (h0 : i ≠ 0) (hlast : i ≠ Fin.last m)
    (hout : i ∉ twoChangeSites y) :
    i ∈ mixedSites y ∧ i ∈ ({a.castSucc,a.succ} : Finset (Fin (m+1))) := by
  obtain ⟨u,v,hu,hv,huv⟩ := edge_incidence h0 hlast
  have hl : i ∈ leftChanges y ↔ y u.castSucc ≠ y u.succ := by
    rw [← hu]; exact mem_leftChanges y u
  have hr : i ∈ rightChanges y ↔ y v.castSucc ≠ y v.succ := by
    rw [← hv]; exact mem_rightChanges y v
  have hex : i ∉ ({0, Fin.last m} : Finset (Fin (m+1))) := by simp [h0,hlast]
  by_cases hleft : y u.castSucc = y u.succ
  · have hua := hs u hleft (Or.inr (hu.symm ▸ hi))
    have hright : y v.castSucc ≠ y v.succ := fun h =>
      huv (hua.trans (hs v h (Or.inl (hv.symm ▸ hi))).symm)
    subst u
    refine ⟨mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mpr
      ⟨hr.mpr hright,fun hh => hl.mp hh hleft⟩),hex⟩,?_⟩
    simp [← hu]
  · have hright : y v.castSucc = y v.succ := by
      by_contra h
      exact hout (mem_inter.mpr ⟨hl.mpr hleft,hr.mpr h⟩)
    have hva := hs v hright (Or.inl (hv.symm ▸ hi))
    subst v
    refine ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mpr
      ⟨hl.mpr hleft,fun hh => hr.mp hh hright⟩),hex⟩,?_⟩
    simp [← hv]

private def bad {m : ℕ} (y : Word (m+1)) (r : ℕ) : Finset (Word (m+1)) :=
  univ.filter (fun x => hammingDist x y = r ∧ jumps x ≤ 2*r+1)

private theorem bad_subset {m r : ℕ} (y : Word (m+1)) (hr : 2 ≤ r)
    (hy : jumps y = 4*r-1) :
    bad y r ⊆ (marked y r (twoChangeSites y ∪ endChangeSites y) ∅) ∪
      ((mixedSites y).biUnion (fun i => marked y r (twoChangeSites y) {i}) ∪
       (doubleMixedFlats y).biUnion (fun a =>
        marked y r (twoChangeSites y) {a.castSucc,a.succ})) := by
  intro x hx
  have hm : 0 < m := by
    have H := card_le_card (subset_univ (changeEdges y))
    rw [changeEdges_card,card_univ,Fintype.card_fin] at H
    omega
  obtain ⟨hd,hj⟩ := (mem_filter.mp hx).2
  by_cases hflat : ∃ a : Fin m, y a.castSucc = y a.succ ∧ touches x y a
  · obtain ⟨a,haf,hat⟩ := hflat
    obtain ⟨⟨h0,hM⟩,huniq⟩ :=
      near_outer_shell_touched_flat x y (by omega) hy hj hd a haf hat
    let T := twoChangeSites y
    let Q := errors x y \ T
    have hsites : ∀ i ∈ Q, i ∈ mixedSites y ∧
        i ∈ ({a.castSucc,a.succ} : Finset (Fin (m+1))) := by
      intro i hi
      obtain ⟨he,hn⟩ := mem_sdiff.mp hi
      have herr := mem_errors.mp he
      exact changed_site_outside_two x y a huniq i herr
        (fun hh => herr (hh.symm ▸ h0)) (fun hh => herr (hh.symm ▸ hM)) hn
    have hLeft : a.castSucc ∉ T := fun h => (mem_rightChanges y a).mp (mem_inter.mp h).2 haf
    have hRight : a.succ ∉ T := fun h => (mem_leftChanges y a).mp (mem_inter.mp h).1 haf
    have hQ (v : Finset (Fin (m+1))) (he : Q = v) : x ∈ marked y r T v := by
      subst v
      apply mem_marked.mpr
      refine ⟨hd,fun i hi => (mem_sdiff.mp hi).1,fun i hi => ?_⟩
      by_cases hh : i ∈ T
      · exact mem_union_left _ hh
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hh⟩)
    apply mem_union_right
    by_cases ha0 : x a.castSucc ≠ y a.castSucc
    · have haL : a.castSucc ∈ Q := mem_sdiff.mpr ⟨mem_errors.mpr ha0,hLeft⟩
      by_cases ha1 : x a.succ ≠ y a.succ
      · have haR : a.succ ∈ Q := mem_sdiff.mpr ⟨mem_errors.mpr ha1,hRight⟩
        have ha : a ∈ doubleMixedFlats y :=
          mem_filter.mpr ⟨mem_univ _,haf,(hsites _ haL).1,(hsites _ haR).1⟩
        have hv : Q = {a.castSucc,a.succ} := by
          ext i
          constructor
          · exact fun h => (hsites _ h).2
          · intro h
            simp only [mem_insert,mem_singleton] at h
            rcases h with rfl|rfl <;> assumption
        exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hQ _ hv⟩)
      · have hv : Q = {a.castSucc} := by
          ext i
          simp only [mem_singleton]
          constructor
          · intro hi
            have hs := (hsites _ hi).2
            simp only [mem_insert,mem_singleton] at hs
            rcases hs with h|rfl
            · exact h
            · exact (ha1 (mem_errors.mp (mem_sdiff.mp hi).1)).elim
          · rintro rfl; exact haL
        exact mem_union_left _ (mem_biUnion.mpr ⟨_,(hsites _ haL).1,hQ _ hv⟩)
    · have haR : a.succ ∈ Q := mem_sdiff.mpr ⟨mem_errors.mpr (hat.resolve_left ha0),hRight⟩
      have hv : Q = {a.succ} := by
        ext i
        simp only [mem_singleton]
        constructor
        · intro hi
          have hs := (hsites _ hi).2
          simp only [mem_insert,mem_singleton] at hs
          rcases hs with rfl|h
          · exact (ha0 (mem_errors.mp (mem_sdiff.mp hi).1)).elim
          · exact h
        · rintro rfl; exact haR
      exact mem_union_left _ (mem_biUnion.mpr ⟨_,(hsites _ haR).1,hQ _ hv⟩)
  · apply mem_union_left
    apply mem_marked.mpr
    refine ⟨hd,empty_subset _,?_⟩
    rw [union_empty]
    intro i hi
    apply no_flat_site y hm i
    intro a ha haf
    apply hflat
    refine ⟨a,haf,?_⟩
    have h := mem_errors.mp hi
    rcases ha with h0|h1
    · exact Or.inl (h0 ▸ h)
    · exact Or.inr (h1 ▸ h)


/-- A quantitative bound on the entire bad part of the outer shell,
according to how many runs of changing edges the center has. -/
theorem near_outer_shell_bound {m r : ℕ} (y : Word (m+1)) (hr : 2 ≤ r)
    (hy : jumps y = 4*r-1) :
    (bad y r).card + ((m+1)-r-2).choose r ≤
      (m+1).choose r+(m+1).choose (r-1) := by
  let T := twoChangeSites y
  let E := endChangeSites y
  let S := mixedSites y
  let F := doubleMixedFlats y
  let b := T.card
  let c := jumps y-b
  obtain ⟨hc,hbc,he,heS,hF,hm⟩ := component_parameters y (by omega)
  change 1≤c at hc
  change b+c=jumps y at hbc
  change E.card≤2 at he
  change S.card+E.card=2*c at heS
  change F.card≤c-1 at hF
  change jumps y+c ≤ m+1 at hm
  let noTouch := marked y r (T∪E) ∅
  let singleTouch := S.biUnion (fun i => marked y r T {i})
  let doubleTouch := F.biUnion (fun a => marked y r T {a.castSucc,a.succ})
  have hsplit : (bad y r).card ≤ (noTouch ∪ (singleTouch ∪ doubleTouch)).card :=
    card_le_card (bad_subset y hr hy)
  have hN : noTouch.card ≤ (b+E.card).choose r := by
    have h := marked_card_le y r (T∪E) ∅
    rw [card_empty,Nat.sub_zero] at h
    exact h.trans (Nat.choose_le_choose r (card_union_le T E))
  have hS : singleTouch.card ≤ S.card * b.choose (r-1) := by
    apply card_biUnion_le_card_mul
    intro i _
    simpa [b] using marked_card_le y r T {i}
  have hD : doubleTouch.card ≤ F.card * b.choose (r-2) := by
    apply card_biUnion_le_card_mul
    intro i _
    have hne : i.castSucc ≠ i.succ := by
      intro h
      have hh := congrArg Fin.val h
      change i.val=i.val+1 at hh
      omega
    simpa [b,hne] using marked_card_le y r T {i.castSucc,i.succ}
  have hu := card_union_le noTouch (singleTouch∪doubleTouch)
  have hu' := card_union_le singleTouch doubleTouch
  have hB := choose_growth (b+E.card) (2-E.card) r (by omega)
  rw [show b+E.card+(2-E.card)=b+2 by omega] at hB
  have hB' := Nat.mul_le_mul_left (2-E.card)
    (Nat.choose_le_choose (r-1) (show b≤b+E.card by omega))
  have hs : S.card=2*(c-1)+(2-E.card) := by omega
  rw [hs, Nat.add_mul] at hS
  have hd := Nat.mul_le_mul_right (b.choose (r-2)) hF
  have hb : b=4*r-1-c := by omega
  have hp := choose_pay_components (m+1) r c hr hc (by omega) (by omega)
  rw [← hb] at hp
  omega


/-- If reinsertion handles the equality cases in the inner shell, the
two layers suffice at the next lower transition threshold. -/
theorem recovered_inner_deletion_benchmark {m d : ℕ} (y : Word (m+1))
    (left right : Word (m+1) → Option Bool) (hd : 4 ≤ d)
    (hy : 4*d-9 ≤ jumps y)
    (hrec : ∀ x : Word (m+1), hammingDist x y = d-3 → jumps x = 2*d-3 →
      2*d-3 < oneJump (left x) (right x) true (jumps x)) :
    ((m+1)-d).choose (d-2) ≤
      ∑ x : Word (m+1),
        lowResidual (left x) (right x) (jumps x) (hammingDist x y) (2*d-3) d := by
  by_cases hh : 4*d-8 ≤ jumps y
  · exact low_residual_high_benchmark y left right (by omega) (Or.inr ⟨Or.inl hd,hh⟩)
  let r := d-2
  have hy' : jumps y = 4*r-1 := by dsimp [r]; omega
  have hr : 2 ≤ r := by dsimp [r]; omega
  let A := univ.filter (fun x : Word (m+1) => hammingDist x y = r)
  let W := A.filter (fun x => 2*r+1 < jumps x)
  let L := univ.filter (fun x : Word (m+1) => hammingDist x y = r-1)
  have hA : A.card = (m+1).choose r := hamming_sphere_choose y r
  have hL : L.card = (m+1).choose (r-1) := hamming_sphere_choose y (r-1)
  have hcover : W.card + (bad y r).card = A.card := by
    unfold W bad
    simpa only [A,filter_filter,not_lt] using
      card_filter_add_card_filter_not (s:=A) (fun x => 2*r+1 < jumps x)
  have hdisj : Disjoint L W := by
    apply disjoint_left.mpr
    intro x hx hw
    simp only [L, mem_filter, mem_univ, true_and] at hx
    simp only [W, A, mem_filter, mem_univ, true_and] at hw
    omega
  have hs : (L∪W).card ≤ ∑ x : Word (m+1),
      lowResidual (left x) (right x) (jumps x) (hammingDist x y) (2*d-3) d := by
    have hU : univ.filter (fun x => x ∈ L∪W) = L∪W := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
    rw [← hU, card_filter]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ L∪W
    · rw [if_pos hx]
      have hb : hammingDist x y + 2 ≤ d ∧
          2*d-3 < oneJump (left x) (right x) true (jumps x) := by
        rcases mem_union.mp hx with h | h
        · simp only [L, mem_filter, mem_univ, true_and] at h
          have hJ := transition_distance_bound x y
          have hD : hammingDist x y = d-3 := by dsimp [r] at h; omega
          have hF : 2*d-3 ≤ jumps x := by dsimp [r] at hy'; omega
          refine ⟨by omega,?_⟩
          by_cases he : jumps x = 2*d-3
          · exact hrec x hD he
          · unfold oneJump
            omega
        · simp only [W,A,mem_filter,mem_univ,true_and] at h
          have hJ := h.2
          have hD := h.1
          dsimp [r] at hJ hD
          unfold oneJump
          omega
      simp [lowResidual,indicator,hb]
    · simp [hx]
  rw [card_union_of_disjoint hdisj,hL] at hs
  have hp := near_outer_shell_bound y hr hy'
  have hdiff : (m+1)-r-2=(m+1)-d := by dsimp [r]; omega
  rw [hdiff] at hp
  change ((m+1)-d).choose r ≤ _
  omega

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

theorem interior_high_residual {p q d : ℕ} (y : Sides p q)
    (hd : 3 ≤ d)
    (hj : 4*d-7 ≤ jumps (glue y) ∨ ((4 ≤ d ∨ 4*d-8 < p+1+q) ∧ 4*d-8 ≤ jumps (glue y))) :
    (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let f (z : Word n) :=
    lowResidual (some (isOne ((E.symm z).1 (Fin.last p))))
      (some (isOne ((E.symm z).2 0))) (jumps z)
      (hammingDist z (glue y)) (2*d-3) d
  have H : (n-d).choose (d-2) ≤ ∑ z : Word n, f z :=
    low_residual_high_benchmark (m:=(p+1)+q) (glue y)
      (fun z => some (isOne ((E.symm z).1 (Fin.last p))))
      (fun z => some (isOne ((E.symm z).2 0))) hd hj
  have he (x : Sides p q) : E x=glue x := rfl
  have hf (x : Sides p q) :
      f (E x)=lowResidual (some (isOne (x.1 (Fin.last p)))) (some (isOne (x.2 0))) (jumps (glue x))
        (hammingDist (glue x) (glue y)) (2*d-3) d := by
    simp only [f,E.symm_apply_apply]
    rw [he]
  calc
    _ ≤ ∑ z : Word n, f z := H
    _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
    _ ≤ interiorResidual y (2*d-3) d := by
      apply sum_le_sum
      intro x _
      rw [hf]
      apply Nat.le_add_right

theorem interior_pair_high_comparison {p q d : ℕ} (y : Sides p q)
    (hd : 3 ≤ d) (hn : d ≤ (p+1)+(q+1))
    (hj : 4*d-7 ≤ jumps (glue y) ∨ ((4 ≤ d ∨ 4*d-8 < p+1+q) ∧ 4*d-8 ≤ jumps (glue y))) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) :=
  interior_comparison_of_residual y hd hn (interior_high_residual y hd hj)

theorem endpoint_pair_high_comparison {m d : ℕ} (y : Word (m+1))
    (hd : 3 ≤ d) (hm : d ≤ m+1)
    (hj : 4*d-7 ≤ jumps y ∨ ((4 ≤ d ∨ 4*d-8 < m) ∧ 4*d-8 ≤ jumps y)) :
    outsideBall (m+2) (2*d-3) d (oneEndpoint y) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) y +
      outsideBall (m+3) (2*d-3) d (fun _=>0) ≤
    outsideBall (m+3) (2*d-3) d (twoEndpoint y) +
      outsideBall (m+2) (2*d-3) d (fun _=>0) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hF := low_residual_high_benchmark y
    (fun x => some (isOne (x (Fin.last m)))) (fun _ => none) hd hj
  have h1 := endpoint_deletion_exact (k:=2*d-3) (d:=d) y (by omega) (by omega)
  have h2 := constant_endpoint_binomial m d hd hm
  have he : 2*d-3-2=2*(d-1)-3 := by omega
  rw [he] at h1
  omega

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

/-- At even cutoff 2r, a word of weight r+1 ending in 1 and on the
boundary cannot end in a pair of ones. -/
theorem even_endpoint_outer_isolated {m r : ℕ} (x : Word (m+2))
    (hw : hammingDist x (fun _ => 0) = r+1) (hj : jumps x = 2*r)
    (hlast : x (Fin.last (m+1)) = 1) : x (Fin.last m).castSucc = 0 := by
  by_contra h
  have h1 : x (Fin.last m).castSucc = 1 := by
    generalize x (Fin.last m).castSucc = v at *
    fin_cases v <;> simp_all
  let a : Fin (m+1) := Fin.last m
  have ha : a.succ = Fin.last (m+1) := Fin.ext rfl
  have hf : x a.castSucc = x a.succ := by rw [ha,hlast]; exact h1
  have hi : (fun _ : Fin (m+2) => (0 : Fin 2)) a.succ ≠ x a.succ := by rw [ha,hlast]; exact (by decide : (0 : Fin 2) ≠ 1)
  have hEnd : (fun _ : Fin (m+2) => (0 : Fin 2)) (Fin.last (m+1)) ≠
    x (Fin.last (m+1)) := by rw [hlast]; exact (by decide : (0 : Fin 2) ≠ 1)
  have hp := HammingLocal.touched_flat_endpoint_penalty (fun _ => 0) x a hf
    (Or.inr hi) (Or.inr hEnd)
  have hz : jumps (fun _ : Fin (m+2) => (0 : Fin 2)) = 0 := by simp [adjacent_sum]
  rw [hz,hammingDist_comm (fun _ => 0) x,hw,hj] at hp
  omega

private def eraseLastOne {m : ℕ} (x : Word (m+2)) : Word (m+2) :=
  Fin.append (m:=m+1) (n:=1) (fun i : Fin (m+1) => x (i.castAdd 1)) (fun _ : Fin 1 => 0)

private theorem append_last_of_word {m : ℕ} (x : Word (m+2)) :
    Fin.append (fun i : Fin (m+1) => x (i.castAdd 1))
      (fun _ : Fin 1 => x (Fin.last (m+1))) = x := by
  funext i
  induction i using Fin.addCases (m:=m+1) (n:=1) with
  | left i => exact Fin.append_left _ _ i
  | right i =>
    rw [Fin.append_right]
    congr 1
    apply Fin.ext
    fin_cases i
    simp [Fin.val_natAdd]

private theorem constant_append_zero (a b : ℕ) :
    Fin.append (fun _ : Fin a => (0 : Fin 2)) (fun _ : Fin b => 0) = fun _ => 0 := by
  funext i
  induction i using Fin.addCases with
  | left i => exact Fin.append_left _ _ i
  | right i => exact Fin.append_right _ _ i

theorem eraseLastOne_injective_on_shell {m : ℕ} :
    Set.InjOn (eraseLastOne (m:=m)) {x : Word (m+2) | x (Fin.last (m+1)) = 1} := by
  intro x hx z hz he
  change x (Fin.last (m+1)) = 1 at hx
  change z (Fin.last (m+1)) = 1 at hz
  have hp : (fun i : Fin (m+1) => x (i.castAdd 1)) =
      (fun i : Fin (m+1) => z (i.castAdd 1)) := by
    funext i
    have h := congrFun he (i.castAdd 1)
    unfold eraseLastOne at h
    simpa only [Fin.append_left] using h
  rw [← append_last_of_word x,← append_last_of_word z,hx,hz,hp]

/-- The exceptional boundary word maps injectively to the ball of
radius r. Its image has last bit zero and gains exactly one transition
when the last one is restored, leaving it outside both counted classes. -/
theorem eraseLastOne_shell {m r : ℕ} (x : Word (m+2))
    (hw : hammingDist x (fun _ => 0) = r+1) (hj : jumps x = 2*r)
    (hlast : x (Fin.last (m+1)) = 1) :
    hammingDist (eraseLastOne x) (fun _ => 0) = r ∧
    jumps (eraseLastOne x) + 1 = 2*r ∧ eraseLastOne x (Fin.last (m+1)) = 0 := by
  have h0 := even_endpoint_outer_isolated x hw hj hlast
  let p : Word (m+1) := fun i => x (i.castAdd 1)
  have hp : p (Fin.last m) = 0 := h0
  have hx : Fin.append p (fun _ : Fin 1 => 1) = x := by
    have h := append_last_of_word x
    rw [hlast] at h
    exact h
  have hl₀ : jumps (fun _ : Fin 1 => (0 : Fin 2)) = 0 := by decide
  have hl₁ : jumps (fun _ : Fin 1 => (1 : Fin 2)) = 0 := by decide
  have hd₀ : hammingDist (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 0) = 0 := by decide
  have hd₁ : hammingDist (fun _ : Fin 1 => (1 : Fin 2)) (fun _ => 0) = 1 := by decide
  have hj₀ := jumps_append p (fun _ : Fin 1 => (0 : Fin 2))
  have hj₁ := jumps_append p (fun _ : Fin 1 => (1 : Fin 2))
  rw [hp,hl₀] at hj₀
  rw [hp,hl₁,hx,hj] at hj₁
  have hbase := constant_append_zero (m+1) 1
  have hw₀ := hamming_append p (fun _ => 0) (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 0)
  have hw₁ := hamming_append p (fun _ => 0) (fun _ : Fin 1 => (1 : Fin 2)) (fun _ => 0)
  rw [hbase,hd₀] at hw₀
  rw [hbase,hd₁,hx,hw] at hw₁
  have he : ((0 : Fin 1).natAdd (m+1)) = Fin.last (m+1) := Fin.ext (by simp)
  change hammingDist (Fin.append p (fun _ : Fin 1 => 0)) (fun _ => 0) = r ∧
    jumps (Fin.append p (fun _ : Fin 1 => 0)) + 1 = 2*r ∧ _
  refine ⟨by omega,?_⟩
  refine ⟨?_,?_⟩
  · simp at hj₀
    norm_num at hj₁
    omega
  · rw [← he,eraseLastOne,Fin.append_right]


theorem even_endpoint_constant_residual_le_ball (m r : ℕ) :
    (∑ x : Word (m+2), lowResidual (some (isOne (x (Fin.last (m+1))))) none
      (jumps x) (hammingDist x (fun _ => 0)) (2*r) (r+2)) +
    (∑ x : Word (m+2), boundaryResidual (some (isOne (x (Fin.last (m+1))))) none
      (jumps x) (hammingDist x (fun _ => 0)) (2*r) (r+2)) ≤
    (univ.filter (fun x : Word (m+2) => hammingDist x (fun _ => 0) ≤ r)).card := by
  let wt (x : Word (m+2)) := hammingDist x (fun _ => 0)
  let last (x : Word (m+2)) := x (Fin.last (m+1))
  let far (x : Word (m+2)) := 2*r < oneJump (some (isOne (last x))) none true (jumps x)
  let bd (x : Word (m+2)) := jumps x = 2*r ∧ last x = 1
  let L := univ.filter (fun x : Word (m+2) => wt x ≤ r ∧ far x)
  let B := univ.filter (fun x : Word (m+2) => wt x ≤ r+1 ∧ bd x)
  let P := univ.filter (fun x : Word (m+2) => wt x ≤ r ∧ bd x)
  let Q := univ.filter (fun x : Word (m+2) => wt x = r+1 ∧ bd x)
  let I := Q.image (eraseLastOne (m:=m))
  let U := univ.filter (fun x : Word (m+2) => wt x ≤ r)
  have hB : B = P∪Q := by
    ext x
    simp only [B,P,Q,mem_filter,mem_univ,true_and,mem_union]
    omega
  have hPQ : Disjoint P Q := by
    refine disjoint_left.mpr (fun x hp hq => ?_)
    simp only [P,Q,mem_filter,mem_univ,true_and] at hp hq
    omega
  have hIQ : I.card = Q.card := by
    apply card_image_of_injOn
    apply eraseLastOne_injective_on_shell.mono
    intro x hx
    exact (mem_filter.mp hx).2.2.2
  have hfar0 (x : Word (m+2)) (h : bd x) : ¬ far x := by
    have hδ : oneDelta (some (isOne (last x))) none true = 0 := by
      rw [h.2]
      decide
    unfold far oneJump
    rw [hδ,h.1]
    omega
  have hLP : Disjoint L P := by
    apply disjoint_left.mpr
    intro x hl hp
    exact hfar0 x (mem_filter.mp hp).2.2 (mem_filter.mp hl).2.2
  have hIinfo (x : Word (m+2)) (hx : x ∈ I) :
      wt x = r ∧ jumps x + 1 = 2*r ∧ last x = 0 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨e,j,h₁⟩ := (mem_filter.mp hw).2
    exact eraseLastOne_shell w e j h₁
  have hLPI : Disjoint (L∪P) I := by
    apply disjoint_left.mpr
    intro x h hI
    obtain ⟨_,hJ,h₀⟩ := hIinfo x hI
    rcases mem_union.mp h with hl|hp
    · have h' := (mem_filter.mp hl).2.2
      change 2*r < oneJump (some (isOne (last x))) none true (jumps x) at h'
      rw [h₀] at h'
      change 2*r < jumps x + 1 at h'
      omega
    · have h' := (mem_filter.mp hp).2.2.2
      rw [h₀] at h'
      exact (by decide : (0 : Fin 2) ≠ 1) h'
  have hsub : (L∪P)∪I ⊆ U := by
    intro x h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp h with h|hi
    · rcases mem_union.mp h with hl|hp
      · exact (mem_filter.mp hl).2.1
      · exact (mem_filter.mp hp).2.1
    · exact (hIinfo x hi).1.le
  have hbound := card_le_card hsub
  rw [card_union_of_disjoint hLPI,card_union_of_disjoint hLP,hIQ] at hbound
  have hBcard : B.card = P.card + Q.card := by rw [hB,card_union_of_disjoint hPQ]
  have hLsum : (∑ x : Word (m+2), lowResidual (some (isOne (last x))) none
      (jumps x) (wt x) (2*r) (r+2)) = L.card := by
    dsimp only [L]
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    simp only [lowResidual,indicator,far,Nat.add_le_add_iff_right]
  have hBsum : (∑ x : Word (m+2), boundaryResidual (some (isOne (last x))) none
      (jumps x) (wt x) (2*r) (r+2)) = B.card := by
    dsimp only [B]
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    have h : wt x+1≤r+2 ↔ wt x≤r+1 := by omega
    simp [boundaryResidual,indicator,isOne,bd,h,and_comm,and_assoc]
  change (∑ x : Word (m+2), lowResidual (some (isOne (last x))) none (jumps x) (wt x)
      (2*r) (r+2)) + (∑ x : Word (m+2), boundaryResidual (some (isOne (last x))) none
      (jumps x) (wt x) (2*r) (r+2)) ≤ U.card
  rw [hLsum,hBsum,hBcard]
  omega


private theorem ball_card_center {n r : ℕ} (y : Word n) :
    (univ.filter (fun x : Word n => hammingDist x (fun _ => 0) ≤ r)).card =
      (univ.filter (fun x : Word n => hammingDist x y ≤ r)).card := by
  let E : Word n ≃ Word n :=
    ⟨fun x i => x i+y i,fun x i => x i-y i,
      fun x => by funext i; simp,fun x => by funext i; simp⟩
  have hE : E (fun _ => 0) = y := by
    funext i
    change 0+y i = _
    simp
  have hD (x : Word n) : hammingDist (E x) (E (fun _ => 0)) =
      hammingDist x (fun _ => 0) := by
    change hammingDist (fun i => x i+y i) (fun i => (0 : Fin 2)+y i) =
      hammingDist x (fun _ => 0)
    exact hammingDist_comp (fun i a => a+y i) (fun _ _ _ h => add_right_cancel h)
  apply card_equiv E
  intro x
  simp only [mem_filter,mem_univ,true_and,← hE,hD]

private theorem oneEndpoint_zero_even (m : ℕ) :
    oneEndpoint (fun _ : Fin (m+1) => 0) = fun _=>0 := by
  funext i
  induction i using Fin.addCases (m:=m+1) (n:=1) with
  | left a => exact Fin.append_left _ _ a
  | right a => exact Fin.append_right _ _ a

private theorem twoEndpoint_zero_even (m : ℕ) :
    twoEndpoint (fun _ : Fin (m+1) => 0) = fun _=>0 := by
  funext i
  induction i using Fin.addCases (m:=m+1) (n:=2) with
  | left a => exact Fin.append_left _ _ a
  | right a =>
    rw [twoEndpoint,Fin.append_right]
    fin_cases a <;> decide

theorem even_constant_outside_upper (m r : ℕ) (hr : 1 ≤ r) :
    outsideBall (m+4) (2*r) (r+2) (fun _=>0) ≤
      outsideBall (m+3) (2*r) (r+2) (fun _=>0) +
      outsideBall (m+2) (2*r-2) (r+1) (fun _=>0) +
      (univ.filter (fun x : Word (m+2) => hammingDist x (fun _=>0) ≤ r)).card := by
  have h := endpoint_deletion_exact (m:=m+1) (k:=2*r) (d:=r+2) (fun _=>0)
    (by omega) (by omega)
  rw [oneEndpoint_zero_even,twoEndpoint_zero_even,show r+2-1=r+1 by omega] at h
  change outsideBall (m+4) (2*r) (r+2) (fun _=>0) =
    outsideBall (m+3) (2*r) (r+2) (fun _=>0) +
      outsideBall (m+2) (2*r-2) (r+1) (fun _=>0) + _ + _ at h
  have h' := even_endpoint_constant_residual_le_ball m r
  rw [h]
  simpa only [← Nat.add_assoc] using Nat.add_le_add_left h'
    (outsideBall (m+3) (2*r) (r+2) (fun _=>0) +
      outsideBall (m+2) (2*r-2) (r+1) (fun _=>0))

/-- The first even cutoff below H1 also admits a same-pair deletion if
the shortened center has sufficiently many transitions. -/
theorem even_endpoint_high_comparison {m r : ℕ} (y : Word (m+2)) (hr : 1 ≤ r)
    (hy : 4*r+1 ≤ jumps y) :
    outsideBall (m+3) (2*r) (r+2) (oneEndpoint y) +
      outsideBall (m+2) (2*r-2) (r+1) y +
      outsideBall (m+4) (2*r) (r+2) (fun _=>0) ≤
    outsideBall (m+4) (2*r) (r+2) (twoEndpoint y) +
      outsideBall (m+3) (2*r) (r+2) (fun _=>0) +
      outsideBall (m+2) (2*r-2) (r+1) (fun _=>0) := by
  have hY := endpoint_deletion_exact (k:=2*r) (d:=r+2) y (by omega) (by omega)
  rw [show r+2-1=r+1 by omega] at hY
  change outsideBall (m+4) (2*r) (r+2) (twoEndpoint y) =
    outsideBall (m+3) (2*r) (r+2) (oneEndpoint y) +
      outsideBall (m+2) (2*r-2) (r+1) y + _ + _ at hY
  have hL := residual_lower_of_large_center y
    (fun x => some (isOne (x (Fin.last (m+1))))) (fun _ => none) (k:=2*r) (d:=r+2)
    (by omega) (by omega)
  rw [show r+2-2=r by omega, ← ball_card_center (r:=r) y] at hL
  have hC := even_constant_outside_upper m r hr
  omega

theorem even_interior_high_comparison {p q r : ℕ} (y : Sides p q) (hr : 1 ≤ r)
    (hy : 4*r+1 ≤ jumps (glue y)) :
    outsideBall ((p+1)+1+(q+1)) (2*r) (r+2) (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*r-2) (r+1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*r) (r+2) (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) (2*r) (r+2) (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*r) (r+2) (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*r-2) (r+1) (fun _=>0) := by
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let l (z : Word n) := some (isOne ((E.symm z).1 (Fin.last p)))
  let u (z : Word n) := some (isOne ((E.symm z).2 0))
  let f (z : Word n) :=
    lowResidual (l z) (u z) (jumps z) (hammingDist z (glue y)) (2*r) (r+2)
  have hG := residual_lower_of_large_center
    (m:=(p+1)+q) (glue y) l u (k:=2*r) (d:=r+2) (by omega) (by omega)
  rw [show r+2-2=r by omega] at hG
  have hRes : (univ.filter (fun x : Word n => hammingDist x (fun _=>0) ≤ r)).card ≤
      interiorResidual y (2*r) (r+2) := by
    calc
      _ = (univ.filter (fun x : Word n => hammingDist x (glue y) ≤ r)).card :=
        ball_card_center (glue y)
      _ ≤ ∑ z : Word n, f z := hG
      _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        simp only [f,l,u,E.symm_apply_apply]
        exact Nat.le_add_right _ _
  have hY := interior_deletion_exact (k:=2*r) (d:=r+2) y (by omega) (by omega)
  rw [show r+2-1=r+1 by omega] at hY
  have hC := even_constant_outside_upper (p+q) r hr
  rw [show p+q+4=(p+1)+2+(q+1) by omega,
    show p+q+3=(p+1)+1+(q+1) by omega,show p+q+2=(p+1)+(q+1) by omega] at hC
  change (univ.filter (fun x : Word ((p+1)+(q+1)) => hammingDist x (fun _=>0) ≤ r)).card ≤ _ at hRes
  omega

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

private def zeroPositions {m : ℕ} (x : Word (m+1)) : Finset (Fin (m+1)) :=
  univ.filter (fun i => x i = 0)

private def finalZero {m : ℕ} (x : Word (m+1)) : Fin (m+1) :=
  if h : (zeroPositions x).Nonempty then (zeroPositions x).max' h else 0

private def eraseTerminalRun {m : ℕ} (x : Word (m+1)) : Word (m+1) :=
  fun i => if i ≤ finalZero x then x i else 0

private lemma eq_one_of_ne_zero (a : Fin 2) (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> simp_all

private theorem zeroPositions_nonempty_of_jumps {m : ℕ} (x : Word (m+1))
    (hJ : 0 < jumps x) : (zeroPositions x).Nonempty := by
  by_contra hn
  have he : x = fun _ => 1 := by
    funext i
    apply eq_one_of_ne_zero
    exact fun h => hn ⟨i, by simp [zeroPositions,h]⟩
  rw [he,adjacent_sum] at hJ
  simp at hJ

private theorem finalZero_properties {m : ℕ} (x : Word (m+1))
    (hJ : 0 < jumps x) :
    x (finalZero x) = 0 ∧ ∀ i : Fin (m+1), finalZero x < i → x i = 1 := by
  let hz := zeroPositions_nonempty_of_jumps x hJ
  unfold finalZero
  rw [dif_pos hz]
  have hm : (zeroPositions x).max' hz ∈ zeroPositions x := max'_mem _ _
  refine ⟨(mem_filter.mp hm).2,?_⟩
  intro i hi
  apply eq_one_of_ne_zero
  intro h
  have hp : i ∈ zeroPositions x := mem_filter.mpr ⟨mem_univ _,h⟩
  exact (not_le_of_gt hi) (le_max' _ _ hp)

theorem finalZero_lt_last {m : ℕ} (x : Word (m+1)) (hJ : 0 < jumps x)
    (hlast : x (Fin.last m) = 1) : finalZero x < Fin.last m := by
  apply lt_of_le_of_ne (Fin.le_last _)
  intro he
  have hz := (finalZero_properties x hJ).1
  rw [he,hlast] at hz
  exact (by decide : (1 : Fin 2) ≠ 0) hz

theorem eraseTerminalRun_last_zero {m : ℕ} (x : Word (m+1)) (hJ : 0 < jumps x)
    (hlast : x (Fin.last m) = 1) : eraseTerminalRun x (Fin.last m) = 0 := by
  unfold eraseTerminalRun
  rw [if_neg (not_le_of_gt (finalZero_lt_last x hJ hlast))]

theorem eraseTerminalRun_weight {m : ℕ} (x : Word (m+1)) (hJ : 0 < jumps x) :
    hammingDist (eraseTerminalRun x) (fun _ => 0) + (m - (finalZero x).val) =
      hammingDist x (fun _ => 0) := by
  let c := finalZero x
  let A := (univ : Finset (Fin (m+1))).filter (fun i => eraseTerminalRun x i ≠ 0)
  let B := (univ : Finset (Fin (m+1))).filter (fun i => x i ≠ 0)
  change A.card + (m-c.val) = B.card
  have hB : B = A ∪ Ioi c := by
    ext i
    simp only [A,B,mem_filter,mem_univ,true_and,mem_union,mem_Ioi]
    by_cases hi : i ≤ c
    · have he : eraseTerminalRun x i = x i := if_pos hi
      simp [he,not_lt_of_ge hi]
    · have he : eraseTerminalRun x i = 0 := if_neg hi
      have hp : x i = 1 := (finalZero_properties x hJ).2 i (lt_of_not_ge hi)
      simp [he,hp,lt_of_not_ge hi]
  have hdis : Disjoint A (Ioi c) := by
    apply disjoint_left.mpr
    intro i ha hb
    have he : eraseTerminalRun x i = 0 := if_neg (not_le_of_gt (mem_Ioi.mp hb))
    exact (mem_filter.mp ha).2 he
  rw [hB,card_union_of_disjoint hdis,Fin.card_Ioi]
  simp

/-- The positive jump count and terminal one ensure the erased run is
preceded by a zero. Only the edge following that zero loses a jump. -/
theorem eraseTerminalRun_jumps {m : ℕ} (x : Word (m+1)) (hJ : 0 < jumps x)
    (hlast : x (Fin.last m) = 1) : jumps (eraseTerminalRun x)+1 = jumps x := by
  let c := finalZero x
  have hc := finalZero_lt_last x hJ hlast
  have hz : x c = 0 := (finalZero_properties x hJ).1
  have hm : c.val < m := hc
  let a : Fin m := ⟨c.val,hm⟩
  have hpoint (i : Fin m) :
      (if eraseTerminalRun x i.castSucc ≠ eraseTerminalRun x i.succ then 1 else 0 : ℕ) +
        (if i = a then 1 else 0) =
      (if x i.castSucc ≠ x i.succ then 1 else 0) := by
    rcases lt_trichotomy i.val c.val with hb | he | hp
    · have h₀ : i.castSucc ≤ c := by change i.val ≤ c.val; omega
      have h₁ : i.succ ≤ c := by change i.val+1 ≤ c.val; omega
      have hn : i ≠ a := fun h => (ne_of_lt hb) (congrArg Fin.val h)
      simp [eraseTerminalRun,show finalZero x = c by rfl,h₀,h₁,hn]
    · have h₀ : i.castSucc = c := Fin.ext he
      have h₁ : c < i.succ := by change c.val < i.val+1; omega
      have ha : i = a := Fin.ext he
      have h₁' := (finalZero_properties x hJ).2 i.succ h₁
      have hx₀ : eraseTerminalRun x i.castSucc = 0 := by
        rw [h₀]
        exact (if_pos le_rfl).trans hz
      have hx₁ : eraseTerminalRun x i.succ = 0 := if_neg (not_le_of_gt h₁)
      rw [hx₀,hx₁,h₀,hz,h₁']
      simp [ha]
    · have h₀ : c < i.castSucc := hp
      have h₁ : c < i.succ := by change c.val < i.val+1; omega
      have hn : i ≠ a := fun h => (ne_of_gt hp) (congrArg Fin.val h)
      have h₀' := (finalZero_properties x hJ).2 i.castSucc h₀
      have h₁' := (finalZero_properties x hJ).2 i.succ h₁
      simp [eraseTerminalRun,show finalZero x = c by rfl,not_le_of_gt h₀,not_le_of_gt h₁,hn,h₀',h₁']
  have hs := sum_congr (s₁:= (univ : Finset (Fin m))) rfl (fun i _ => hpoint i)
  rw [sum_add_distrib,← adjacent_sum,← adjacent_sum] at hs
  simpa using hs

/-- The weight difference determines the deleted length, so deleting an
entire terminal run is injective on a fixed weight shell. -/
theorem eraseTerminalRun_injective_on_shell {m w : ℕ} :
    Set.InjOn (eraseTerminalRun (m:=m))
      {x : Word (m+1) | hammingDist x (fun _ => 0) = w ∧
        0 < jumps x ∧ x (Fin.last m) = 1} := by
  intro x hx z hz he
  obtain ⟨hxw,hxJ,_⟩ := hx
  obtain ⟨hzw,hzJ,_⟩ := hz
  have h1 := eraseTerminalRun_weight x hxJ
  have h2 := eraseTerminalRun_weight z hzJ
  rw [he,hxw] at h1
  rw [hzw] at h2
  have h₀ := (finalZero x).isLt
  have h₁ := (finalZero z).isLt
  have hcut : finalZero x = finalZero z := Fin.ext (by omega)
  funext i
  by_cases hi : i ≤ finalZero x
  · have hj : i ≤ finalZero z := hcut ▸ hi
    have h := congrFun he i
    simpa [eraseTerminalRun,hi,hj] using h
  · have hi' := lt_of_not_ge hi
    have hj' : finalZero z < i := hcut ▸ hi'
    exact ((finalZero_properties x hxJ).2 i hi').trans
      ((finalZero_properties z hzJ).2 i hj').symm

theorem all_endpoint_constant_residual_le_ball (m k r : ℕ) (hk : 0 < k) :
    (∑ x : Word (m+2), lowResidual (some (isOne (x (Fin.last (m+1))))) none
      (jumps x) (hammingDist x (fun _ => 0)) k (r+2)) +
    (∑ x : Word (m+2), boundaryResidual (some (isOne (x (Fin.last (m+1))))) none
      (jumps x) (hammingDist x (fun _ => 0)) k (r+2)) ≤
    (univ.filter (fun x : Word (m+2) => hammingDist x (fun _ => 0) ≤ r)).card := by
  let wt (x : Word (m+2)) := hammingDist x (fun _ => 0)
  let last (x : Word (m+2)) := x (Fin.last (m+1))
  let far (x : Word (m+2)) := k < oneJump (some (isOne (last x))) none true (jumps x)
  let bd (x : Word (m+2)) := jumps x = k ∧ last x = 1
  let L := univ.filter (fun x : Word (m+2) => wt x ≤ r ∧ far x)
  let B := univ.filter (fun x : Word (m+2) => wt x ≤ r+1 ∧ bd x)
  let P := univ.filter (fun x : Word (m+2) => wt x ≤ r ∧ bd x)
  let Q := univ.filter (fun x : Word (m+2) => wt x = r+1 ∧ bd x)
  let I := Q.image (eraseTerminalRun (m:=m+1))
  let U := univ.filter (fun x : Word (m+2) => wt x ≤ r)
  have hB : B = P∪Q := by
    ext x
    simp only [B,P,Q,mem_filter,mem_univ,true_and,mem_union]
    omega
  have hPQ : Disjoint P Q := by
    refine disjoint_left.mpr (fun x hp hq => ?_)
    simp only [P,Q,mem_filter,mem_univ,true_and] at hp hq
    omega
  have hIQ : I.card = Q.card := by
    apply card_image_of_injOn
    apply (eraseTerminalRun_injective_on_shell (m:=m+1) (w:=r+1)).mono
    intro x hx
    obtain ⟨hw,hj,hb⟩ := (mem_filter.mp hx).2
    exact ⟨hw,by omega,hb⟩
  have hfar0 (x : Word (m+2)) (h : bd x) : ¬ far x := by
    have hδ : oneDelta (some (isOne (last x))) none true = 0 := by
      rw [h.2]
      decide
    unfold far oneJump
    rw [hδ,h.1]
    omega
  have hLP : Disjoint L P := by
    apply disjoint_left.mpr
    intro x hl hp
    exact hfar0 x (mem_filter.mp hp).2.2 (mem_filter.mp hl).2.2
  have hIinfo (x : Word (m+2)) (hx : x ∈ I) :
      wt x ≤ r ∧ jumps x + 1 = k ∧ last x = 0 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨e,j,h₁⟩ := (mem_filter.mp hw).2
    have hj : 0 < jumps w := by omega
    have hpos := finalZero_lt_last w hj h₁
    have hwt := eraseTerminalRun_weight w hj
    have hj' := eraseTerminalRun_jumps w hj h₁
    have hend := eraseTerminalRun_last_zero w hj h₁
    change (finalZero w).val < m+1 at hpos
    change hammingDist w (fun _=>0)=r+1 at e
    have hlen : 1 ≤ (m+1)-(finalZero w).val := by omega
    change hammingDist (eraseTerminalRun w) (fun _=>0) + ((m+1)-(finalZero w).val) =
      hammingDist w (fun _=>0) at hwt
    rw [e] at hwt
    exact ⟨by change hammingDist (eraseTerminalRun w) (fun _=>0) ≤ r; omega,by omega,hend⟩
  have hLPI : Disjoint (L∪P) I := by
    apply disjoint_left.mpr
    intro x h hI
    obtain ⟨_,hJ,h₀⟩ := hIinfo x hI
    rcases mem_union.mp h with hl|hp
    · have h' := (mem_filter.mp hl).2.2
      change k < oneJump (some (isOne (last x))) none true (jumps x) at h'
      rw [h₀] at h'
      change k < jumps x + 1 at h'
      omega
    · have h' := (mem_filter.mp hp).2.2.2
      rw [h₀] at h'
      exact (by decide : (0 : Fin 2) ≠ 1) h'
  have hsub : (L∪P)∪I ⊆ U := by
    intro x h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp h with h|hi
    · rcases mem_union.mp h with hl|hp
      · exact (mem_filter.mp hl).2.1
      · exact (mem_filter.mp hp).2.1
    · exact (hIinfo x hi).1
  have hbound := card_le_card hsub
  rw [card_union_of_disjoint hLPI,card_union_of_disjoint hLP,hIQ] at hbound
  have hBcard : B.card = P.card + Q.card := by rw [hB,card_union_of_disjoint hPQ]
  have hLsum : (∑ x : Word (m+2), lowResidual (some (isOne (last x))) none
      (jumps x) (wt x) k (r+2)) = L.card := by
    dsimp only [L]
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    simp only [lowResidual,indicator,far,Nat.add_le_add_iff_right]
  have hBsum : (∑ x : Word (m+2), boundaryResidual (some (isOne (last x))) none
      (jumps x) (wt x) k (r+2)) = B.card := by
    dsimp only [B]
    rw [card_filter]
    apply sum_congr rfl
    intro x _
    have h : wt x+1≤r+2 ↔ wt x≤r+1 := by omega
    simp [boundaryResidual,indicator,isOne,bd,h,and_comm,and_assoc]
  change (∑ x : Word (m+2), lowResidual (some (isOne (last x))) none (jumps x) (wt x)
      k (r+2)) + (∑ x : Word (m+2), boundaryResidual (some (isOne (last x))) none
      (jumps x) (wt x) k (r+2)) ≤ U.card
  rw [hLsum,hBsum,hBcard]
  omega


private theorem ball_card_center_cutoff {n r : ℕ} (y : Word n) :
    (univ.filter (fun x : Word n => hammingDist x (fun _ => 0) ≤ r)).card =
      (univ.filter (fun x : Word n => hammingDist x y ≤ r)).card := by
  let E : Word n ≃ Word n :=
    ⟨fun x i => x i+y i,fun x i => x i-y i,
      fun x => by funext i; simp,fun x => by funext i; simp⟩
  have hE : E (fun _ => 0) = y := by
    funext i
    change 0+y i = _
    simp
  have hD (x : Word n) : hammingDist (E x) (E (fun _ => 0)) =
      hammingDist x (fun _ => 0) := by
    change hammingDist (fun i => x i+y i) (fun i => (0 : Fin 2)+y i) =
      hammingDist x (fun _ => 0)
    exact hammingDist_comp (fun i a => a+y i) (fun _ _ _ h => add_right_cancel h)
  apply card_equiv E
  intro x
  simp only [mem_filter,mem_univ,true_and,← hE,hD]

private theorem oneEndpoint_zero_cutoff (m : ℕ) :
    oneEndpoint (fun _ : Fin (m+1) => 0) = fun _=>0 := by
  funext i
  induction i using Fin.addCases (m:=m+1) (n:=1) with
  | left a => exact Fin.append_left _ _ a
  | right a => exact Fin.append_right _ _ a

private theorem twoEndpoint_zero_cutoff (m : ℕ) :
    twoEndpoint (fun _ : Fin (m+1) => 0) = fun _=>0 := by
  funext i
  induction i using Fin.addCases (m:=m+1) (n:=2) with
  | left a => exact Fin.append_left _ _ a
  | right a =>
    rw [twoEndpoint,Fin.append_right]
    fin_cases a <;> decide

theorem all_constant_outside_upper (m k r : ℕ) (hk : 2 ≤ k) :
    outsideBall (m+4) k (r+2) (fun _=>0) ≤
      outsideBall (m+3) k (r+2) (fun _=>0) +
      outsideBall (m+2) (k-2) (r+1) (fun _=>0) +
      (univ.filter (fun x : Word (m+2) => hammingDist x (fun _=>0) ≤ r)).card := by
  have h := endpoint_deletion_exact (m:=m+1) (k:=k) (d:=r+2) (fun _=>0)
    (by omega) (by omega)
  rw [oneEndpoint_zero_cutoff,twoEndpoint_zero_cutoff,show r+2-1=r+1 by omega] at h
  change outsideBall (m+4) k (r+2) (fun _=>0) =
    outsideBall (m+3) k (r+2) (fun _=>0) +
      outsideBall (m+2) (k-2) (r+1) (fun _=>0) + _ + _ at h
  have h' := all_endpoint_constant_residual_le_ball m k r (by omega)
  rw [h]
  simpa only [← Nat.add_assoc] using Nat.add_le_add_left h'
    (outsideBall (m+3) k (r+2) (fun _=>0) +
      outsideBall (m+2) (k-2) (r+1) (fun _=>0))

/-- Every cutoff at least two admits a same-pair deletion if
the shortened center has sufficiently many transitions. -/
theorem all_endpoint_high_comparison {m k r : ℕ} (y : Word (m+2)) (hk : 2 ≤ k)
    (hy : k+2*r < jumps y) :
    outsideBall (m+3) k (r+2) (oneEndpoint y) +
      outsideBall (m+2) (k-2) (r+1) y +
      outsideBall (m+4) k (r+2) (fun _=>0) ≤
    outsideBall (m+4) k (r+2) (twoEndpoint y) +
      outsideBall (m+3) k (r+2) (fun _=>0) +
      outsideBall (m+2) (k-2) (r+1) (fun _=>0) := by
  have hY := endpoint_deletion_exact (k:=k) (d:=r+2) y (by omega) (by omega)
  rw [show r+2-1=r+1 by omega] at hY
  change outsideBall (m+4) k (r+2) (twoEndpoint y) =
    outsideBall (m+3) k (r+2) (oneEndpoint y) +
      outsideBall (m+2) (k-2) (r+1) y + _ + _ at hY
  have hL := residual_lower_of_large_center y
    (fun x => some (isOne (x (Fin.last (m+1))))) (fun _ => none) (k:=k) (d:=r+2)
    (by omega) (by omega)
  rw [show r+2-2=r by omega, ← ball_card_center_cutoff (r:=r) y] at hL
  have hC := all_constant_outside_upper m k r hk
  omega

theorem all_interior_high_comparison {p q k r : ℕ} (y : Sides p q) (hk : 2 ≤ k)
    (hy : k+2*r < jumps (glue y)) :
    outsideBall ((p+1)+1+(q+1)) k (r+2) (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (k-2) (r+1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) k (r+2) (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) k (r+2) (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) k (r+2) (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (k-2) (r+1) (fun _=>0) := by
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let l (z : Word n) := some (isOne ((E.symm z).1 (Fin.last p)))
  let u (z : Word n) := some (isOne ((E.symm z).2 0))
  let f (z : Word n) :=
    lowResidual (l z) (u z) (jumps z) (hammingDist z (glue y)) k (r+2)
  have hG := residual_lower_of_large_center
    (m:=(p+1)+q) (glue y) l u (k:=k) (d:=r+2) (by omega) (by omega)
  rw [show r+2-2=r by omega] at hG
  have hRes : (univ.filter (fun x : Word n => hammingDist x (fun _=>0) ≤ r)).card ≤
      interiorResidual y k (r+2) := by
    calc
      _ = (univ.filter (fun x : Word n => hammingDist x (glue y) ≤ r)).card :=
        ball_card_center_cutoff (glue y)
      _ ≤ ∑ z : Word n, f z := hG
      _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        simp only [f,l,u,E.symm_apply_apply]
        exact Nat.le_add_right _ _
  have hY := interior_deletion_exact (k:=k) (d:=r+2) y (by omega) (by omega)
  rw [show r+2-1=r+1 by omega] at hY
  have hC := all_constant_outside_upper (p+q) k r hk
  rw [show p+q+4=(p+1)+2+(q+1) by omega,
    show p+q+3=(p+1)+1+(q+1) by omega,show p+q+2=(p+1)+(q+1) by omega] at hC
  change (univ.filter (fun x : Word ((p+1)+(q+1)) => hammingDist x (fun _=>0) ≤ r)).card ≤ _ at hRes
  omega
end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges RunCounts
namespace RunCounts.Deletion
private theorem residuals_cover_ball {m k r : ℕ} (y : Word (m+1))
    (l u : Word (m+1) → Option Bool)
    (h : ∀ x : Word (m+1), hammingDist x y ≤ r →
      1 ≤ lowResidual (l x) (u x) (jumps x) (hammingDist x y) k (r+2) +
        boundaryResidual (l x) (u x) (jumps x) (hammingDist x y) k (r+2)) :
    (univ.filter (fun x : Word (m+1) => hammingDist x y ≤ r)).card ≤
      ∑ x : Word (m+1), (lowResidual (l x) (u x) (jumps x) (hammingDist x y) k (r+2) +
        boundaryResidual (l x) (u x) (jumps x) (hammingDist x y) k (r+2)) := by
  rw [card_filter]
  apply sum_le_sum
  intro x _
  split
  · exact h x ‹_›
  · omega

private theorem endpoint_boundary_recovery {m k r : ℕ} (y : Word (m+1))
    (hy : k+2*r ≤ jumps y) :
    (univ.filter (fun x : Word (m+1) => hammingDist x y ≤ r)).card ≤
      ∑ x : Word (m+1), (lowResidual (some (isOne (x (Fin.last m)))) none
        (jumps x) (hammingDist x y) k (r+2) +
        boundaryResidual (some (isOne (x (Fin.last m)))) none
          (jumps x) (hammingDist x y) k (r+2)) := by
  apply residuals_cover_ball
  intro x hx
  have hb := transition_distance_bound x y
  have hj : k ≤ jumps x := by omega
  by_cases hJ : k < jumps x
  · have hlarge : k < oneJump (some (isOne (x (Fin.last m)))) none true (jumps x) := by
      unfold oneJump
      omega
    simp [lowResidual,indicator,hx,hlarge]
  · have he : jumps x=k := by omega
    have hd₁ : hammingDist x y+1 ≤ r+2 := by omega
    have hd₂ : hammingDist x y+2 ≤ r+2 := by omega
    by_cases ht : x (Fin.last m) = 1
    · have hv : boundaryResidual (some (isOne (x (Fin.last m)))) none
          (jumps x) (hammingDist x y) k (r+2) = 1 := by
        simp [boundaryResidual,indicator,isOne,ht,he,hd₁]
      omega
    · have hv : lowResidual (some (isOne (x (Fin.last m)))) none
          (jumps x) (hammingDist x y) k (r+2) = 1 := by
        simp [lowResidual,indicator,isOne,oneJump,oneDelta,exteriorEdge,edge,ht,he,hd₂]
      omega

private theorem interior_boundary_recovery {m k r : ℕ} (y : Word (m+1)) (i : Fin m)
    (hf : y i.castSucc = y i.succ) (hy : k+2*r ≤ jumps y+1) :
    (univ.filter (fun x : Word (m+1) => hammingDist x y ≤ r)).card ≤
      ∑ x : Word (m+1), (lowResidual (some (isOne (x i.castSucc))) (some (isOne (x i.succ)))
        (jumps x) (hammingDist x y) k (r+2) +
        boundaryResidual (some (isOne (x i.castSucc))) (some (isOne (x i.succ)))
          (jumps x) (hammingDist x y) k (r+2)) := by
  apply residuals_cover_ball
  intro x hx
  have hb := transition_distance_bound x y
  have hh : k < jumps x+2 := by omega
  by_cases hj : k < jumps x
  · have hlarge : k < oneJump (some (isOne (x i.castSucc))) (some (isOne (x i.succ))) true (jumps x) := by
      unfold oneJump
      omega
    simp [lowResidual,indicator,hx,hlarge]
  · have hmatch : x i.castSucc = y i.castSucc ∧ x i.succ = y i.succ := by
      by_contra he
      have hp := HammingLocal.touched_flat_edge_penalty x y i hf (not_and_or.mp he)
      omega
    have hsame : x i.castSucc=x i.succ := hmatch.1.trans (hf.trans hmatch.2.symm)
    rw [hsame]
    have hd₁ : hammingDist x y+1 ≤ r+2 := by omega
    have hd₂ : hammingDist x y+2 ≤ r+2 := by omega
    have hJ' : jumps x ≤ k := by omega
    by_cases ht : x i.succ = 1
    · have hv : boundaryResidual (some (isOne (x i.succ))) (some (isOne (x i.succ)))
          (jumps x) (hammingDist x y) k (r+2) = 1 := by
        simp [boundaryResidual,indicator,isOne,ht,hd₁,hJ',hh]
      omega
    · have hv : lowResidual (some (isOne (x i.succ))) (some (isOne (x i.succ)))
          (jumps x) (hammingDist x y) k (r+2) = 1 := by
        simp [lowResidual,indicator,isOne,oneJump,oneDelta,exteriorEdge,edge,ht,hd₂,hh]
      omega

theorem endpoint_general_protected_comparison {m k r : ℕ} (y : Word (m+2)) (hk : 2 ≤ k)
    (hy : k+2*r ≤ jumps y) :
    outsideBall (m+3) k (r+2) (oneEndpoint y) +
      outsideBall (m+2) (k-2) (r+1) y +
      outsideBall (m+4) k (r+2) (fun _=>0) ≤
    outsideBall (m+4) k (r+2) (twoEndpoint y) +
      outsideBall (m+3) k (r+2) (fun _=>0) +
      outsideBall (m+2) (k-2) (r+1) (fun _=>0) := by
  have hY := endpoint_deletion_exact (k:=k) (d:=r+2) y (by omega) (by omega)
  rw [show r+2-1=r+1 by omega] at hY
  change outsideBall (m+4) k (r+2) (twoEndpoint y) =
    outsideBall (m+3) k (r+2) (oneEndpoint y) +
      outsideBall (m+2) (k-2) (r+1) y + _ + _ at hY
  have hL := endpoint_boundary_recovery y hy
  rw [← ball_card_center_cutoff (r:=r) y,sum_add_distrib] at hL
  have hC := all_constant_outside_upper m k r hk
  omega

set_option maxHeartbeats 800000 in
theorem interior_general_protected_comparison {p q k r : ℕ} (y : Sides p q) (hk : 2 ≤ k)
    (hflat : y.1 (Fin.last p) = y.2 0)
    (hy : k+2*r ≤ jumps (glue y)+1) :
    outsideBall ((p+1)+1+(q+1)) k (r+2) (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (k-2) (r+1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) k (r+2) (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) k (r+2) (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) k (r+2) (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (k-2) (r+1) (fun _=>0) := by
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let l (z : Word n) := some (isOne ((E.symm z).1 (Fin.last p)))
  let u (z : Word n) := some (isOne ((E.symm z).2 0))
  let f (z : Word n) :=
    lowResidual (l z) (u z) (jumps z) (hammingDist z (glue y)) k (r+2) +
      boundaryResidual (l z) (u z) (jumps z) (hammingDist z (glue y)) k (r+2)
  let i : Fin ((p+1)+q) := ⟨p,by omega⟩
  have h₀ : i.castSucc = (Fin.last p).castAdd (q+1) := Fin.ext rfl
  have h₁ : i.succ = (0 : Fin (q+1)).natAdd (p+1) := Fin.ext rfl
  have hf : glue y i.castSucc = glue y i.succ := by
    rw [h₀,h₁]
    simpa [glue] using hflat
  have hFunL (z : Word n) : (E.symm z).1 (Fin.last p) = z i.castSucc := by
    rw [h₀]
    try rfl
  have hFunR (z : Word n) : (E.symm z).2 0 = z i.succ := by
    rw [h₁]
    try rfl
  have hG : (univ.filter (fun x : Word n => hammingDist x (glue y) ≤ r)).card ≤
      ∑ z : Word n, f z := by
    have h := interior_boundary_recovery (m:=(p+1)+q) (k:=k) (r:=r)
      (glue y) i hf hy
    refine h.trans_eq (sum_congr rfl ?_)
    intro z _
    simp only [f,l,u,hFunL,hFunR]
  have hRes : (univ.filter (fun x : Word n => hammingDist x (fun _=>0) ≤ r)).card ≤
      interiorResidual y k (r+2) := by
    calc
      _ = (univ.filter (fun x : Word n => hammingDist x (glue y) ≤ r)).card :=
        ball_card_center_cutoff (glue y)
      _ ≤ ∑ z : Word n, f z := hG
      _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        simp only [f,l,u,E.symm_apply_apply]
        rfl
  have hY := interior_deletion_exact (k:=k) (d:=r+2) y (by omega) (by omega)
  rw [show r+2-1=r+1 by omega] at hY
  have hC := all_constant_outside_upper (p+q) k r hk
  rw [show p+q+4=(p+1)+2+(q+1) by omega,
    show p+q+3=(p+1)+1+(q+1) by omega,
    show p+q+2=(p+1)+(q+1) by omega] at hC
  change outsideBall ((p+1)+2+(q+1)) k (r+2) (fun _=>0) ≤
    outsideBall ((p+1)+1+(q+1)) k (r+2) (fun _=>0) +
    outsideBall ((p+1)+(q+1)) (k-2) (r+1) (fun _=>0) +
    (univ.filter (fun x : Word ((p+1)+(q+1)) => hammingDist x (fun _=>0) ≤ r)).card at hC
  change (univ.filter (fun x : Word ((p+1)+(q+1)) => hammingDist x (fun _=>0) ≤ r)).card ≤ _ at hRes
  omega


end RunCounts.Deletion
end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

theorem terminal_residual_decompose {m : ℕ} (y : Word (m+1)) (k r : ℕ) :
    (∑ x : Word (m+1), lowResidual (some (isOne (x (Fin.last m)))) none
      (jumps x) (hammingDist x y) k (r+2)) +
    (∑ x : Word (m+1), boundaryResidual (some (isOne (x (Fin.last m)))) none
      (jumps x) (hammingDist x y) k (r+2)) =
    (univ.filter (fun x : Word (m+1) => hammingDist x y ≤ r ∧ k ≤ jumps x)).card +
    (univ.filter (fun x : Word (m+1) => hammingDist x y = r+1 ∧ jumps x = k ∧
      x (Fin.last m) = 1)).card := by
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hb : x (Fin.last m) = 1 <;>
    simp [hb,isOne,oneJump,oneDelta,exteriorEdge,edge,lowResidual,boundaryResidual,indicator] <;>
    split_ifs <;> omega


private theorem opposite_terminal_shell {m k w : ℕ} (hk : k%2=1) :
    (univ.filter (fun x : Word (m+1) => hammingDist x (fun _=>1) = w ∧
      jumps x=k ∧ x (Fin.last m)=1)).card =
    (univ.filter (fun x : Word (m+1) => hammingDist x (fun _=>0) = w ∧
      jumps x=k ∧ x (Fin.last m)=1)).card := by
  let E : Word (m+1) ≃ Word (m+1) :=
    ⟨fun x i => x i.rev + 1, fun x i => x i.rev - 1,
      fun x => by funext i; simp, fun x => by funext i; simp⟩
  have hJ (x : Word (m+1)) : jumps (E x)=jumps x := by
    rw [adjacent_sum,adjacent_sum]
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    simp only [E,Equiv.coe_fn_mk,Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply]
    apply if_congr _ rfl rfl
    constructor
    · intro h e
      exact h (congrArg (· + 1) e.symm)
    · intro h e
      exact h (add_right_cancel e).symm
  have hD (x : Word (m+1)) : hammingDist (E x) (fun _=>0)=hammingDist x (fun _=>1) := by
    symm
    unfold hammingDist
    apply card_equiv Fin.revPerm
    intro i
    have h (b : Fin 2) : b + 1 ≠ 0 ↔ b ≠ 1 := by fin_cases b <;> decide
    simp [E,h]
  have hlast (x : Word (m+1)) (hx : jumps x=k) :
      E x (Fin.last m)=1 ↔ x (Fin.last m)=1 := by
    have hp := jumps_mod_two x
    rw [hx,hk] at hp
    have hne : x 0 ≠ x (Fin.last m) := by intro h; simp [h] at hp
    change x (Fin.last m).rev + 1 = 1 ↔ _
    rw [Fin.rev_last]
    have bitRel (a b : Fin 2) (h : a ≠ b) : a+1=1 ↔ b=1 := by
      fin_cases a <;> fin_cases b <;> first | decide | exact (h rfl).elim
    exact bitRel _ _ hne
  apply card_equiv E
  intro x
  simp only [mem_filter,mem_univ,true_and,hJ,hD]
  by_cases h : jumps x=k
  · simp [h,hlast x h]
  · simp [h]

private theorem const_small_outside_empty {m d : ℕ} (b : Fin 2) (hd : 3 ≤ d) :
    (univ.filter (fun x : Word (m+1) => hammingDist x (fun _=>b) ≤ d-2 ∧
      2*d-3 ≤ jumps x)).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨he,hj⟩ := (mem_filter.mp hx).2
  have hb := transition_distance_bound (fun _=>b) x
  have hzero : jumps (fun _ : Fin (m+1) => b)=0 := by simp [adjacent_sum]
  rw [hzero,zero_add,hammingDist_comm] at hb
  omega

/-- At the odd diagonal the two constant shortened centers have the
same endpoint residual, by reversing and complementing the boundary shell. -/
theorem constant_shortened_terminal_comparison (m d : ℕ) (b : Fin 2) (hd : 3 ≤ d) :
    outsideBall (m+2) (2*d-3) d (oneEndpoint (fun _=>b)) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>b) +
      outsideBall (m+3) (2*d-3) d (fun _=>0) =
    outsideBall (m+3) (2*d-3) d (twoEndpoint (fun _=>b)) +
      outsideBall (m+2) (2*d-3) d (fun _=>0) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hh (b' : Fin 2) := endpoint_deletion_exact (m:=m) (k:=2*d-3) (d:=d) (fun _=>b')
    (by omega) (by omega)
  have hcut : 2*d-3-2=2*(d-1)-3 := by omega
  have hd' : d-2+2=d := by omega
  have hres (b' : Fin 2) := terminal_residual_decompose (fun _ : Fin (m+1)=>b') (2*d-3) (d-2)
  rw [hd'] at hres
  have hBench (b' : Fin 2) :
      outsideBall (m+3) (2*d-3) d (twoEndpoint (fun _=>b')) =
      outsideBall (m+2) (2*d-3) d (oneEndpoint (fun _=>b')) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>b') +
      (univ.filter (fun x : Word (m+1) => hammingDist x (fun _=>b') = d-2+1 ∧
        jumps x=2*d-3 ∧ x (Fin.last m)=1)).card := by
    have h := hh b'
    have hr := hres b'
    rw [const_small_outside_empty b' hd, zero_add] at hr
    rw [hcut] at h
    omega
  have h₁ : oneEndpoint (fun _ : Fin (m+1)=>0) = fun _=>0 := by
    funext i
    induction i using Fin.addCases (m:=m+1) (n:=1) with
    | left a => exact Fin.append_left _ _ _ 
    | right a => exact Fin.append_right _ _ _
  have h₂ : twoEndpoint (fun _ : Fin (m+1)=>0) = fun _=>0 := by
    funext i
    induction i using Fin.addCases (m:=m+1) (n:=2) with
    | left a => exact Fin.append_left _ _ _
    | right a =>
      rw [twoEndpoint,Fin.append_right]
      fin_cases a <;> decide
  have hb := hBench b
  have h0 := hBench 0
  rw [h₁,h₂] at h0
  have he := opposite_terminal_shell (m:=m) (k:=2*d-3) (w:=d-2+1) (by omega)
  have hbit (c : Fin 2) : c=0 ∨ c=1 := by fin_cases c <;> decide
  rcases hbit b with hb'|hb'
  · rw [hb'] at hb ⊢
    omega
  · rw [hb'] at hb ⊢
    omega

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

private theorem binary_flip_ne (b : Fin 2) : b+1 ≠ b := by
  fin_cases b <;> decide

private theorem single_flip_distance {m : ℕ} (y : Word (m+1)) (a : Fin (m+1)) :
    hammingDist (Function.update y a (y a+1)) y = 1 := by
  have h : (univ.filter fun j => Function.update y a (y a+1) j ≠ y j) = {a} := by
    ext i
    by_cases hi : i=a
    · subst i
      simp [binary_flip_ne]
    · simp [hi,Function.update_of_ne]
  exact (congrArg Finset.card h).trans (card_singleton a)

/-- Each flat edge supplies a different distance-one word whose jump
count does not go down. The center supplies one additional word. -/
theorem terminal_small_layer_card {m : ℕ} (y : Word (m+1)) :
    m+1-jumps y ≤
      (univ.filter (fun x : Word (m+1) => hammingDist x y ≤ 1 ∧ jumps y ≤ jumps x)).card := by
  classical
  let A : Finset (Fin m) := univ.filter (fun i => y i.castSucc=y i.succ)
  let f (i : Fin m) := Function.update y i.castSucc (y i.castSucc+1)
  let T := univ.filter (fun x : Word (m+1) => hammingDist x y ≤ 1 ∧ jumps y ≤ jumps x)
  have hA : A.card+jumps y=m := by
    have hh := card_filter_add_card_filter_not (s:=(univ : Finset (Fin m)))
      (fun i => y i.castSucc=y i.succ)
    have hjump : (univ.filter (fun i : Fin m => y i.castSucc ≠ y i.succ)).card=jumps y := by
      rw [adjacent_sum,card_filter]
    rw [← hjump]
    simpa only [A,card_univ,Fintype.card_fin] using hh
  have hT : insert y (A.image f) ⊆ T := by
    intro x hx
    rcases mem_insert.mp hx with rfl | he
    · exact mem_filter.mpr ⟨mem_univ _,by simp⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hdist := single_flip_distance y i.castSucc
      have hflat := (mem_filter.mp hi).2
      have hchange : f i i.castSucc ≠ y i.castSucc := by simp [f,binary_flip_ne]
      have hpen := HammingLocal.touched_flat_edge_penalty (f i) y i hflat (Or.inl hchange)
      change hammingDist (f i) y = 1 at hdist
      exact mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩
  have hnot : y ∉ A.image f := by
    intro hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    have hh := single_flip_distance y i.castSucc
    change hammingDist (f i) y=1 at hh
    rw [he,hammingDist_self] at hh
    contradiction
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hne
    have hidx : i.castSucc ≠ j.castSucc := fun eq => hne (Fin.castSucc_inj.mp eq)
    have hh := congrFun he i.castSucc
    simp only [f,Function.update_self,Function.update_of_ne hidx] at hh
    exact binary_flip_ne _ hh
  have hc := card_le_card hT
  rw [card_insert_of_notMem hnot,card_image_of_injective A hinj] at hc
  change _ ≤ T.card
  omega

end RunCounts.Deletion

end

section
open Finset OMA.S_mo_491521 RunCounts RunCounts.Deletion

private theorem terminal_radius_three_all {m : ℕ} (y : Word (m+1))
    (hm : 6 ≤ m+1)
    (hA : m+1-3 ≤
      (univ.filter (fun x : Word (m+1) => hammingDist x y≤1 ∧ 3≤jumps x)).card +
      (univ.filter (fun x : Word (m+1) => hammingDist x y=2 ∧ jumps x=3 ∧ x (Fin.last m)=1)).card) :
    outsideBall (m+2) 3 3 (oneEndpoint y) +
      outsideBall (m+1) 1 2 y +
      outsideBall (m+3) 3 3 (fun _=>0) ≤
    outsideBall (m+3) 3 3 (twoEndpoint y) +
      outsideBall (m+2) 3 3 (fun _=>0) +
      outsideBall (m+1) 1 2 (fun _=>0) := by
  have hR := terminal_residual_decompose y 3 1
  simp only [Nat.reduceAdd] at hR
  have hY := endpoint_deletion_exact (k:=3) (d:=3) y (by decide) (by decide)
  have hC := constant_endpoint_binomial m 3 (by decide) (by omega)
  simp only [Nat.reduceSub,Nat.reduceMul,Nat.choose_one_right] at hC
  change outsideBall (m+3) 3 3 (twoEndpoint y) =
    outsideBall (m+2) 3 3 (oneEndpoint y) + outsideBall (m+1) 1 2 y + _ + _ at hY
  omega
end

section
open Finset OMA.S_mo_491521 R5PathEdges RunCounts RunCounts.Deletion RunCounts.ThreeShell

private theorem one_error_inner_sites {m : ℕ} (y : Word (m+1)) (hJ : jumps y=3) :
    ∃ T : Finset (Fin (m+1)), T.card=2 ∧
      ∀ (x : Word (m+1)) (a : Fin (m+1)),
        hammingDist x y=1 → jumps x≤1 → x a≠y a → a∈T := by
  have hn : (internalCuts y).Nonempty := card_pos.mp (by rw [internalCuts_card,hJ]; decide)
  let top := (internalCuts y).max' hn
  have htop : top∈internalCuts y := max'_mem _ _
  refine ⟨(internalCuts y).erase top,by rw [card_erase_of_mem htop,internalCuts_card,hJ],?_⟩
  intro x a hD hx ha
  have budget := HammingLocal.exact_transition_deficit x y
  change jumps y + (if x 0≠y 0 then 1 else 0) +
    (if x (Fin.last m)≠y (Fin.last m) then 1 else 0) + 2*_ + 2*_ =
    jumps x + 2*hammingDist x y at budget
  have h0 : a≠0 := by
    intro he
    subst a
    rw [if_pos ha] at budget
    omega
  have hlast : a≠Fin.last m := by
    intro he
    subst a
    rw [if_pos ha] at budget
    omega
  have hpos : 0<a.val := by
    by_contra h
    exact h0 (Fin.ext (by change a.val=0; omega))
  have hlt : a.val < m := by
    by_contra h
    exact hlast (Fin.ext (by have := a.isLt; simp; omega))
  let prev : Fin m := ⟨a.val-1,by omega⟩
  let next : Fin m := ⟨a.val,hlt⟩
  have hp : prev.succ=a := Fin.ext (by change a.val-1+1=a.val; omega)
  have hq : next.castSucc=a := Fin.ext rfl
  have changing (i : Fin m) (he : x i.castSucc≠y i.castSucc ∨ x i.succ≠y i.succ) :
      y i.castSucc≠y i.succ := by
    intro hflat
    have hpen := HammingLocal.touched_flat_edge_penalty x y i hflat he
    omega
  have hprev : a∈internalCuts y := hp ▸ (internalCuts_mem_succ y prev).mpr
    (changing prev (Or.inr (hp.symm ▸ ha)))
  have hnext : next.succ∈internalCuts y := (internalCuts_mem_succ y next).mpr
    (changing next (Or.inl (hq.symm ▸ ha)))
  have hnxt : a<next.succ := by change a.val<a.val+1; omega
  exact mem_erase.mpr ⟨ne_of_lt (hnxt.trans_le (le_max' _ _ hnext)),hprev⟩

private theorem one_error_inner_sites_two {m : ℕ} (y : Word (m+1))
    (hm : 3 ≤ m) (hJ : jumps y=2)
    (hedges : ∀ i : Fin m, y i.castSucc≠y i.succ → i.val=0 ∨ i.val+1=m) :
    ∀ (x : Word (m+1)) (a : Fin (m+1)),
      hammingDist x y=1 → jumps x≤1 → x a≠y a →
      a∈({0,Fin.last m} : Finset (Fin (m+1))) := by
  intro x a hD hx ha
  by_contra h
  have h0 : 0<a.val := by
    by_contra he
    exact h (mem_insert.mpr (Or.inl (Fin.ext (by change a.val=0; omega))))
  have hlast : a.val < m := by
    by_contra he
    have hbound := a.isLt
    exact h (mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext (by simp; omega)))))
  let prev : Fin m := ⟨a.val-1,by omega⟩
  let next : Fin m := ⟨a.val,hlast⟩
  have hp : prev.succ=a := Fin.ext (by change a.val-1+1=a.val; omega)
  have hq : next.castSucc=a := Fin.ext rfl
  have changed (i : Fin m) (he : x i.castSucc≠y i.castSucc ∨ x i.succ≠y i.succ) :
      y i.castSucc≠y i.succ := by
    intro hf
    have hp := HammingLocal.touched_flat_edge_penalty x y i hf he
    omega
  have hA := hedges prev (changed prev (Or.inr (hp.symm ▸ ha)))
  have hB := hedges next (changed next (Or.inl (hq.symm ▸ ha)))
  change a.val-1=0 ∨ a.val-1+1=m at hA
  change a.val=0 ∨ a.val+1=m at hB
  omega

private theorem interior_three_good_count {m : ℕ} (y : Word (m+1)) (e : Fin m)
    (hm : 3 ≤ m)
    (hy : jumps y=3 ∨ (jumps y=2 ∧ ∀ i : Fin m, y i.castSucc≠y i.succ → i.val=0 ∨ i.val+1=m))
    (hf : y e.castSucc=y e.succ) :
    m+1-3 ≤ (univ.filter (fun x : Word (m+1) =>
      hammingDist x y≤1 ∧ 2≤jumps x ∧ x e.castSucc=x e.succ)).card := by
  classical
  have hjy : 2≤jumps y := by rcases hy with h | ⟨h,_⟩ <;> omega
  obtain ⟨A,hA,hbad⟩ : ∃ A : Finset (Fin (m+1)), A.card≤2 ∧
      ∀ (x : Word (m+1)) (a : Fin (m+1)),
        hammingDist x y=1 → jumps x≤1 → x a≠y a → a∈A := by
    rcases hy with h | ⟨h,hs⟩
    · obtain ⟨A,hA,hbad⟩ := one_error_inner_sites y h
      exact ⟨A,by omega,hbad⟩
    · exact ⟨{0,Fin.last m},card_le_two,one_error_inner_sites_two y hm h hs⟩
  let B : Finset (Fin (m+1)) := {e.castSucc,e.succ}
  let Good := SDiff.sdiff (univ : Finset (Fin (m+1))) (A∪B)
  let f (a : Fin (m+1)) := Function.update y a (y a+1)
  let S := univ.filter (fun x : Word (m+1) =>
      hammingDist x y≤1 ∧ 2≤jumps x ∧ x e.castSucc=x e.succ)
  have hblock : (A∪B).card≤4 := by
    have hb : B.card≤2 := card_le_two
    exact (card_union_le A B).trans (by omega)
  have hsize : Good.card = m+1-(A∪B).card := by
    simp only [Good,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have hinj : Function.Injective f := by
    intro a b he
    by_contra h
    have he' := congrFun he a
    simp only [f,Function.update_self,Function.update_of_ne h] at he'
    exact binary_flip_ne _ he'
  have hmap : insert y (Good.image f) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _,by simp,by omega,hf⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have hb := (mem_sdiff.mp ha).2
      have hga : a∉A := fun h=>hb (mem_union_left _ h)
      have hgb : a∉B := fun h=>hb (mem_union_right _ h)
      have hleft : e.castSucc≠a := by
        intro h
        exact hgb (by simp [B,←h])
      have hright : e.succ≠a := by
        intro h
        exact hgb (by simp [B,←h])
      have hD : hammingDist (f a) y=1 := single_flip_distance y a
      have hf' : f a e.castSucc=f a e.succ := by
        simpa [f,Function.update_of_ne hleft,Function.update_of_ne hright] using hf
      have hj : 2≤jumps (f a) := by
        by_contra hn
        have hne : f a a≠y a := by simp [f,binary_flip_ne]
        exact hga (hbad _ a hD (by omega) hne)
      exact mem_filter.mpr ⟨mem_univ _,by omega,hj,hf'⟩
  have hnot : y∉Good.image f := by
    intro h
    obtain ⟨a,_,he⟩ := mem_image.mp h
    have hD : hammingDist (f a) y=1 := single_flip_distance y a
    rw [he,hammingDist_self] at hD
    contradiction
  have hc := card_le_card hmap
  rw [card_insert_of_notMem hnot,card_image_of_injective Good hinj,hsize] at hc
  change _ ≤ S.card
  omega

private theorem interior_three_score (a : Fin 2) (j e : ℕ)
    (hj : 2≤j) (he : e≤1) :
    1 ≤ lowResidual (some (isOne a)) (some (isOne a)) j e 3 3 +
      boundaryResidual (some (isOne a)) (some (isOne a)) j e 3 3 := by
  have he₁ : e+1≤3 := by omega
  have he₂ : e+2≤3 := by omega
  by_cases hJ : 3<j
  · have hl : 3<oneJump (some (isOne a)) (some (isOne a)) true j := by
      unfold oneJump
      omega
    simp [lowResidual,indicator,he₂,hl]
  · have hj' : j≤3 := by omega
    have hj'' : 3<j+2 := by omega
    by_cases ha : a=1
    · have h : boundaryResidual (some (isOne a)) (some (isOne a)) j e 3 3=1 := by
        simp [boundaryResidual,indicator,isOne,ha,he₁,hj',hj'']
      omega
    · have h : lowResidual (some (isOne a)) (some (isOne a)) j e 3 3=1 := by
        simp [lowResidual,indicator,isOne,oneJump,oneDelta,exteriorEdge,RunCounts.Deletion.edge,ha,he₂,hj'']
      omega

private theorem interior_three_comparison {p q : ℕ} (y : Sides p q)
    (hm : 4≤(p+1)+(q+1))
    (hJ : jumps (glue y)=3 ∨ (jumps (glue y)=2 ∧
      ∀ i : Fin (p+1+q), glue y i.castSucc≠glue y i.succ → i.val=0 ∨ i.val+1=p+1+q))
    (he : y.1 (Fin.last p)=y.2 0) :
    outsideBall ((p+1)+1+(q+1)) 3 3 (insertOne y false) +
      outsideBall ((p+1)+(q+1)) 1 2 (glue y) +
      outsideBall ((p+1)+2+(q+1)) 3 3 (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) 3 3 (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) 3 3 (fun _=>0) +
      outsideBall ((p+1)+(q+1)) 1 2 (fun _=>0) := by
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let e : Fin ((p+1)+q) := ⟨p,by omega⟩
  have h₀ : e.castSucc = (Fin.last p).castAdd (q+1) := Fin.ext rfl
  have h₁ : e.succ = (0 : Fin (q+1)).natAdd (p+1) := Fin.ext rfl
  have hf : glue y e.castSucc=glue y e.succ := by
    rw [h₀,h₁]
    simpa [glue] using he
  let f (x : Word n) :=
    lowResidual (some (isOne (x e.castSucc))) (some (isOne (x e.succ))) (jumps x) (hammingDist x (glue y)) 3 3 +
      boundaryResidual (some (isOne (x e.castSucc))) (some (isOne (x e.succ))) (jumps x) (hammingDist x (glue y)) 3 3
  have hG := interior_three_good_count (m:=p+1+q) (glue y) e (by omega) hJ hf
  have hres : n-3 ≤ interiorResidual y 3 3 := by
    refine hG.trans ?_
    calc
      _ ≤ ∑ x : Word n, f x := by
        rw [card_filter]
        apply sum_le_sum
        intro x _
        split
        · rename_i H
          dsimp only [f]
          rw [H.2.2]
          exact interior_three_score _ _ _ H.2.1 H.1
        · omega
      _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
      _ = _ := by
        apply sum_congr rfl
        intro x _
        change f (glue x) = _
        simp [f,h₀,h₁,glue,L,R]
  have hY := interior_deletion_exact (k:=3) (d:=3) y (by decide) (by decide)
  have hC := constant_endpoint_binomial (p+1+q) 3 (by decide) (by omega)
  rw [show p+1+q+3=(p+1)+2+(q+1) by omega,
      show p+1+q+2=(p+1)+1+(q+1) by omega,
      show p+1+q+1=(p+1)+(q+1) by omega] at hC
  simp only [Nat.reduceSub,Nat.reduceMul,Nat.choose_one_right] at hC
  simp only [Nat.reduceSub] at hY
  dsimp [n] at hres
  omega

end

section
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

/-- One touched flat edge uses two units of transition deficit in addition
to the two units used when both physical endpoints have errors. -/
theorem touched_flat_two_endpoints {m : ℕ} (x y : Word (m+1)) (i : Fin m)
    (hf : y i.castSucc=y i.succ)
    (hTouch : x i.castSucc≠y i.castSucc ∨ x i.succ≠y i.succ)
    (h0 : x 0≠y 0) (hM : x (Fin.last m)≠y (Fin.last m)) :
    jumps y+4 ≤ jumps x+2*hammingDist x y := by
  let A (j : Fin m) := if x j.castSucc≠y j.castSucc ∧ x j.succ≠y j.succ then 1 else 0
  let B (j : Fin m) := if y j.castSucc=y j.succ ∧ x j.castSucc≠x j.succ then 1 else 0
  have hone : 1 ≤ A i+B i := by
    by_cases hx : x i.castSucc=x i.succ
    · have hl : x i.castSucc≠y i.castSucc :=
        hTouch.elim id (fun h => by simpa only [←hx,←hf] using h)
      have hr : x i.succ≠y i.succ := by simpa only [←hx,←hf] using hl
      simp [A,B,hl,hr]
    · simp [A,B,hf,hx]
  have ha : A i ≤ ∑ j,A j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hb : B i ≤ ∑ j,B j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hdef := HammingLocal.exact_transition_deficit x y
  change jumps y+(if x 0≠y 0 then 1 else 0)+(if x (Fin.last m)≠y (Fin.last m) then 1 else 0)+
    2*(∑ j,A j)+2*(∑ j,B j)=jumps x+2*hammingDist x y at hdef
  rw [if_pos h0,if_pos hM] at hdef
  omega

theorem lower_outer_shell_flat {m r : ℕ} (x y : Word (m+1))
    (hy : jumps y=4*r-2) (hr : 2 ≤ r) (hx : jumps x≤2*r+1)
    (hd : hammingDist x y=r) (a : Fin m) (ha : y a.castSucc=y a.succ)
    (ht : x a.castSucc≠y a.castSucc ∨ x a.succ≠y a.succ) :
    (x 0=y 0 ∨ x (Fin.last m)=y (Fin.last m)) ∧
    ∀ b : Fin m, y b.castSucc=y b.succ →
      x b.castSucc≠y b.castSucc ∨ x b.succ≠y b.succ → b=a := by
  constructor
  · by_contra! hb
    have hpen := touched_flat_two_endpoints x y a ha ht hb.1 hb.2
    omega
  · intro b hb ht'
    by_contra hne
    have hpen := HammingLocal.two_touched_flats_penalty x y b a hne hb ha ht' ht
    omega

/-- The union of sites incident to a changing edge leaves out exactly the
flat physical endpoints among the two physical ends. -/
theorem component_length_with_ends {m : ℕ} (y : Word (m+1))
    (hm : 0 < m) (hy : 0 < jumps y) :
    let c := jumps y-(twoChangeSites y).card
    jumps y+c+2-(endChangeSites y).card ≤ m+1 := by
  let A := leftChanges y
  let B := rightChanges y
  let E : Finset (Fin (m+1)) := {0, Fin.last m}
  have hE : E.card=2 := card_pair (fun h=>by
    have he := congrArg Fin.val h
    simp at he
    omega)
  have heq : (A∪B)∩E=endChangeSites y := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,he⟩ := mem_inter.mp hi
      apply mem_inter.mpr
      refine ⟨?_,he⟩
      rcases mem_union.mp hi with hl|hr
      · apply mem_union_left
        exact mem_sdiff.mpr ⟨hl,fun hr=>by
          rcases mem_insert.mp he with h|h
          · exact zero_not_leftChanges y (h ▸ hl)
          · exact last_not_rightChanges y (mem_singleton.mp h ▸ hr)⟩
      · apply mem_union_right
        exact mem_sdiff.mpr ⟨hr,fun hl=>by
          rcases mem_insert.mp he with h|h
          · exact zero_not_leftChanges y (h ▸ hl)
          · exact last_not_rightChanges y (mem_singleton.mp h ▸ hr)⟩
    · intro hi
      obtain ⟨hi,he⟩ := mem_inter.mp hi
      apply mem_inter.mpr
      refine ⟨?_,he⟩
      rcases mem_union.mp hi with hl|hr
      · exact mem_union_left _ (mem_sdiff.mp hl).1
      · exact mem_union_right _ (mem_sdiff.mp hr).1
  have hAB := card_union_add_card_inter A B
  have hU := card_union_add_card_inter (A∪B) E
  have hA : A.card=jumps y := by simp [A,leftChanges,changeEdges_card]
  have hB : B.card=jumps y := by simp [B,rightChanges,changeEdges_card]
  have hT : (A∩B).card=(twoChangeSites y).card := rfl
  have hc := card_le_card (subset_univ ((A∪B)∪E))
  rw [card_univ,Fintype.card_fin] at hc
  rw [hE,heq] at hU
  rw [hA,hB,hT] at hAB
  have hle : (twoChangeSites y).card ≤ jumps y := by
    rw [←hA,←hT]
    exact card_le_card inter_subset_left
  dsimp only
  omega

/-- A flat edge separates the two components that reach the physical
endpoints when both endpoint edges change. -/
theorem end_changes_le_component_count {m : ℕ} (y : Word (m+1))
    (hy : 0 < jumps y) (hf : ∃ a : Fin m, y a.castSucc=y a.succ) :
    (endChangeSites y).card ≤ jumps y-(twoChangeSites y).card := by
  let c := jumps y-(twoChangeSites y).card
  obtain ⟨hc,_,hE,_,_,_⟩ := component_parameters y hy
  change 1 ≤ c at hc
  change (endChangeSites y).card ≤ c
  by_cases he : (endChangeSites y).card ≤ 1
  · omega
  have h2 : (endChangeSites y).card=2 := by omega
  have hm : 0 < m := by obtain ⟨a,_⟩ := hf; exact Nat.pos_of_ne_zero (fun hz=>by subst m; exact Fin.elim0 a)
  let E : Finset (Fin (m+1)) := {0, Fin.last m}
  have hE2 : E.card=2 := card_pair (fun h=>by
    have hv := congrArg Fin.val h
    simp at hv
    omega)
  have hEq : endChangeSites y=E :=
    eq_of_subset_of_card_le inter_subset_right (by rw [h2,hE2])
  have hf0 : (0 : Fin (m+1)) ∈ endChangeSites y := by rw [hEq]; simp [E]
  have hfM : Fin.last m ∈ endChangeSites y := by rw [hEq]; simp [E]
  have hr0 : (0 : Fin (m+1)) ∈ rightChanges y := by
    rcases mem_union.mp (mem_inter.mp hf0).1 with hl|hr
    · exact (zero_not_leftChanges y (mem_sdiff.mp hl).1).elim
    · exact (mem_sdiff.mp hr).1
  have hlM : Fin.last m ∈ leftChanges y := by
    rcases mem_union.mp (mem_inter.mp hfM).1 with hl|hr
    · exact (mem_sdiff.mp hl).1
    · exact (last_not_rightChanges y (mem_sdiff.mp hr).1).elim
  let flats := univ.filter (fun i : Fin m=>y i.castSucc=y i.succ)
  have hn : flats.Nonempty := by
    obtain ⟨a,ha⟩ := hf
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  let a := flats.min' hn
  have ha := (mem_filter.mp (min'_mem flats hn)).2
  change y a.castSucc=y a.succ at ha
  have ha0 : 0 < a.val := by
    by_contra! h
    let z : Fin m := ⟨0,hm⟩
    have heq : a=z := Fin.ext (by change a.val=0; omega)
    have hz : z.castSucc = 0 := rfl
    have hs := (mem_rightChanges y z).mp (hz.symm ▸ hr0)
    exact hs (heq ▸ ha)
  let b : Fin m := ⟨a.val-1,by omega⟩
  have hba : b.succ=a.castSucc := Fin.ext (by change a.val-1+1=a.val; omega)
  have hb : y b.castSucc≠y b.succ := by
    intro h
    have hmin := min'_le flats b (mem_filter.mpr ⟨mem_univ _,h⟩)
    change a.val≤a.val-1 at hmin
    omega
  have hDiff : a.castSucc ∈ leftChanges y \ rightChanges y :=
    mem_sdiff.mpr ⟨hba ▸ (mem_leftChanges y b).mpr hb,
      fun h => (mem_rightChanges y a).mp h ha⟩
  have hLast : Fin.last m ∈ leftChanges y \ rightChanges y :=
    mem_sdiff.mpr ⟨hlM,last_not_rightChanges y⟩
  have hne : a.castSucc≠Fin.last m := by
    intro h
    have heq := congrArg Fin.val h
    change a.val=m at heq
    have := a.isLt
    omega
  have hCnt := card_le_card (show {a.castSucc,Fin.last m} ⊆ leftChanges y \ rightChanges y from by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact hDiff
    · exact hLast)
  have hCd : ((leftChanges y) \ rightChanges y).card = c := by
    have hsum := card_sdiff_add_card_inter (leftChanges y) (rightChanges y)
    have hL : (leftChanges y).card = jumps y := by simp [leftChanges,changeEdges_card]
    have hT : (leftChanges y ∩ rightChanges y).card = (twoChangeSites y).card := rfl
    dsimp only [c]
    omega
  rw [card_pair hne,hCd] at hCnt
  change 2 ≤ c at hCnt
  omega

private def physicalEnds (m : ℕ) : Finset (Fin (m+1)) := {0,Fin.last m}

private def flatEnds {m : ℕ} (y : Word (m+1)) : Finset (Fin (m+1)) :=
  physicalEnds m \ endChangeSites y

private def endNeighbor {m : ℕ} (hm : 0 < m) (i : Fin (m+1)) : Fin (m+1) :=
  ⟨if i=0 then 1 else m-1, by split <;> omega⟩

theorem endNeighbor_ne {m : ℕ} (hm : 0 < m) (i : Fin (m+1)) (hi : i ∈ physicalEnds m) :
    i ≠ endNeighbor hm i := by
  intro he
  have hh := congrArg Fin.val he
  change i.val=(if i=0 then 1 else m-1) at hh
  rcases mem_insert.mp hi with h|h
  · simp [h] at hh
  · have hil : i=Fin.last m := mem_singleton.mp h
    have hi0 : i≠0 := by
      intro e
      have := congrArg Fin.val (hil.symm.trans e)
      simp at this
      omega
    rw [if_neg hi0,hil,Fin.val_last] at hh
    omega

private theorem end_pair_at_flat {m : ℕ} (hm : 0 < m) (y : Word (m+1))
    (a : Fin m) (ha : y a.castSucc=y a.succ)
    (i : Fin (m+1)) (hi : i ∈ physicalEnds m)
    (hi' : i ∈ ({a.castSucc,a.succ} : Finset (Fin (m+1)))) :
    i ∈ flatEnds y ∧ ({a.castSucc,a.succ} : Finset (Fin (m+1))) = {i,endNeighbor hm i} := by
  rcases mem_insert.mp hi with h|h
  · subst i
    have hz : a.castSucc=0 := by
      rcases mem_insert.mp hi' with e|e
      · exact e.symm
      · have ee := congrArg Fin.val (mem_singleton.mp e)
        change 0=a.val+1 at ee
        omega
    have hn : a.succ=endNeighbor hm (0 : Fin (m+1)) := by
      apply Fin.ext
      have ee := congrArg Fin.val hz
      change a.val=0 at ee
      simp [endNeighbor,ee]
    have hB : (0 : Fin (m+1)) ∉ rightChanges y := by
      rw [←hz,mem_rightChanges]
      exact not_not_intro ha
    exact ⟨mem_sdiff.mpr ⟨hi,fun hh => by
      rcases mem_union.mp (mem_inter.mp hh).1 with h|h
      · exact zero_not_leftChanges y (mem_sdiff.mp h).1
      · exact hB (mem_sdiff.mp h).1⟩, by rw [hz,hn]⟩
  · have hlast : i=Fin.last m := mem_singleton.mp h
    have hs : a.succ=i := by
      rcases mem_insert.mp hi' with e|e
      · have ee := congrArg Fin.val (hlast.symm.trans e)
        change m=a.val at ee
        have := a.isLt
        omega
      · exact (mem_singleton.mp e).symm
    have hi0 : i≠0 := by
      intro e
      have := congrArg Fin.val (hlast.symm.trans e)
      simp at this
      omega
    have hn : a.castSucc=endNeighbor hm i := by
      apply Fin.ext
      have ee := congrArg Fin.val (hs.trans hlast)
      change a.val+1=m at ee
      simp [endNeighbor,hi0]
      omega
    have hA : i ∉ leftChanges y := by
      rw [←hs,mem_leftChanges]
      exact not_not_intro ha
    refine ⟨mem_sdiff.mpr ⟨hi,fun hh => ?_⟩,?_⟩
    · rcases mem_union.mp (mem_inter.mp hh).1 with h|h
      · exact hA (mem_sdiff.mp h).1
      · exact last_not_rightChanges y (hlast ▸ (mem_sdiff.mp h).1)
    · rw [hs,hn,pair_comm]

private theorem at_most_one_end_error {m : ℕ} (x y : Word (m+1))
    (he : x 0=y 0 ∨ x (Fin.last m)=y (Fin.last m))
    {i j : Fin (m+1)} (hi : i ∈ physicalEnds m) (hj : j ∈ physicalEnds m)
    (hxi : x i≠y i) (hxj : x j≠y j) : i=j := by
  simp only [physicalEnds,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · rfl
  · exact (he.elim hxi hxj).elim
  · exact (he.elim hxj hxi).elim
  · rfl

private def lowerBad {m : ℕ} (y : Word (m+1)) (r : ℕ) : Finset (Word (m+1)) :=
  univ.filter (fun x => hammingDist x y=r ∧ jumps x≤2*r+1)

private theorem inter_pair_single {α : Type} [DecidableEq α]
    (Q : Finset α) (a b : α) (ha : a∈Q) (hb : b∉Q) :
    Q∩{a,b}={a} := by
  ext i
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨h,h'|h'⟩
    · exact h'
    · exact (hb (h' ▸ h)).elim
  · rintro rfl
    exact ⟨ha,Or.inl rfl⟩

/-- At deficit three, an outer-shell error support either avoids all flat
edges or has one of the indicated shapes outside the two-change sites. -/
theorem lower_bad_support {m r : ℕ} (y : Word (m+1)) (hm : 0 < m)
    (hr : 2 ≤ r) (hy : jumps y=4*r-2) (x : Word (m+1)) (hx : x ∈ lowerBad y r) :
    let Q := errors x y \ twoChangeSites y
    errors x y ⊆ twoChangeSites y ∪ endChangeSites y ∨
    (∃ j ∈ mixedSites y, Q={j} ∨ ∃ i ∈ endChangeSites y, Q={j,i}) ∨
    (∃ a ∈ doubleMixedFlats y, Q={a.castSucc,a.succ} ∨
      ∃ i ∈ endChangeSites y, Q={a.castSucc,a.succ,i}) ∨
    (∃ i ∈ flatEnds y, Q={i} ∨ Q={i,endNeighbor hm i}) := by
  let T := twoChangeSites y
  let E := endChangeSites y
  let Q := errors x y \ T
  change errors x y ⊆ T ∪ E ∨ _
  obtain ⟨hd,hj⟩ := (mem_filter.mp hx).2
  by_cases hflat : ∃ a : Fin m, y a.castSucc=y a.succ ∧ touches x y a
  · obtain ⟨a,haf,hat⟩ := hflat
    obtain ⟨he,huniq⟩ := lower_outer_shell_flat x y hy hr hj hd a haf hat
    let G : Finset (Fin (m+1)) := {a.castSucc,a.succ}
    let R := Q \ G
    have hEphys : E ⊆ physicalEnds m := inter_subset_right
    have hErr (i : Fin (m+1)) (hi : i ∈ Q) : x i≠ y i := mem_errors.mp (mem_sdiff.mp hi).1
    have hRest : R ⊆ E := by
      intro i hi
      obtain ⟨hiQ,hiG⟩ := mem_sdiff.mp hi
      have hn : i ∈ T ∪ E := no_flat_site y hm i (by
        intro b hb hbFlat
        have hb' : touches x y b := hb.elim
          (fun h => Or.inl (h ▸ hErr i hiQ))
          (fun h => Or.inr (h ▸ hErr i hiQ))
        have e := huniq b hbFlat hb'
        subst b
        exact hiG (by simpa only [G,mem_insert,mem_singleton] using hb))
      exact (mem_union.mp hn).resolve_left (mem_sdiff.mp hiQ).2
    have hRcount : R.card ≤ 1 := card_le_one.mpr (by
      intro i hi j hj
      exact at_most_one_end_error x y he (hEphys (hRest hi)) (hEphys (hRest hj))
        (hErr i (mem_sdiff.mp hi).1) (hErr j (mem_sdiff.mp hj).1))
    have hR : R=∅ ∨ ∃ i ∈ E, R={i} := by
      rcases R.eq_empty_or_nonempty with h|h
      · exact Or.inl h
      · have hcard : R.card=1 := by have := card_pos.mpr h; omega
        obtain ⟨i,hi⟩ := card_eq_one.mp hcard
        exact Or.inr ⟨i,hRest (hi.symm ▸ mem_singleton_self i),hi⟩
    have hNotL : a.castSucc ∉ T := fun h => (mem_rightChanges y a).mp (mem_inter.mp h).2 haf
    have hNotR : a.succ ∉ T := fun h => (mem_leftChanges y a).mp (mem_inter.mp h).1 haf
    have hLeft : a.castSucc ∈ Q ↔ x a.castSucc≠y a.castSucc := by
      simp [Q,mem_errors,hNotL]
    have hRight : a.succ ∈ Q ↔ x a.succ≠y a.succ := by
      simp [Q,mem_errors,hNotR]
    by_cases hPhysical : ∃ i ∈ Q, i ∈ G ∧ i ∈ physicalEnds m
    · obtain ⟨i,hiQ,hiG,hip⟩ := hPhysical
      obtain ⟨hiFlat,hG⟩ := end_pair_at_flat hm y a haf i hip hiG
      have hSub : Q ⊆ G := by
        intro j hj
        by_contra! hjG
        have hjR : j ∈ R := mem_sdiff.mpr ⟨hj,hjG⟩
        have heq := at_most_one_end_error x y he hip (hEphys (hRest hjR))
          (hErr i hiQ) (hErr j hj)
        exact hjG (heq ▸ hiG)
      refine Or.inr (Or.inr (Or.inr ⟨i,hiFlat,?_⟩))
      have hS : Q ⊆ {i,endNeighbor hm i} := hG ▸ hSub
      by_cases hn : endNeighbor hm i ∈ Q
      · exact Or.inr (Subset.antisymm hS (by
          intro j hj
          rcases mem_insert.mp hj with rfl|hj
          · exact hiQ
          · exact (mem_singleton.mp hj).symm ▸ hn))
      · exact Or.inl (Subset.antisymm (by
          intro j hj
          rcases mem_insert.mp (hS hj) with h|h
          · exact mem_singleton.mpr h
          · exact (hn (mem_singleton.mp h ▸ hj)).elim)
          (singleton_subset_iff.mpr hiQ))
    · have hMixed (i : Fin (m+1)) (hi : i ∈ Q) (hg : i ∈ G) : i ∈ mixedSites y := by
        have hp : i ∉ physicalEnds m := fun hh => hPhysical ⟨i,hi,hg,hh⟩
        exact (changed_site_outside_two x y a huniq i (hErr i hi)
          (fun h => hp (h.symm ▸ mem_insert_self _ _))
          (fun h => hp (h.symm ▸ mem_insert_of_mem (mem_singleton_self _)))
          (mem_sdiff.mp hi).2).1
      have hUnion : (Q ∩ G) ∪ R=Q := by
        ext i
        by_cases h : i∈G <;> simp [R,h]
      have hSingle (j : Fin (m+1)) (hj : j∈mixedSites y) (hc : Q∩G={j}) :
          ∃ z ∈ mixedSites y, Q={z} ∨ ∃ i∈E, Q={z,i} := by
        refine ⟨j,hj,?_⟩
        rw [←hUnion,hc]
        rcases hR with h|⟨i,hi,h⟩
        · exact Or.inl (by simp [h])
        · exact Or.inr ⟨i,hi,by simp [h]⟩
      by_cases haL : a.castSucc ∈ Q
      · have hL := hMixed _ haL (mem_insert_self _ _)
        by_cases haR : a.succ ∈ Q
        · have hR' := hMixed _ haR (mem_insert_of_mem (mem_singleton_self _))
          have haF : a ∈ doubleMixedFlats y := mem_filter.mpr ⟨mem_univ _,haf,hL,hR'⟩
          have hc : Q∩G=G := inter_eq_right.mpr (by
            intro i hi
            rcases mem_insert.mp hi with rfl|h
            · exact haL
            · exact (mem_singleton.mp h).symm ▸ haR)
          refine Or.inr (Or.inr (Or.inl ⟨a,haF,?_⟩))
          change Q={a.castSucc,a.succ} ∨ ∃ i ∈ E, Q={a.castSucc,a.succ,i}
          rw [←hUnion,hc]
          rcases hR with h|⟨i,hi,h⟩
          · exact Or.inl (by simp [h,G])
          · exact Or.inr ⟨i,hi,by simp [h,G]⟩
        · exact Or.inr (Or.inl (hSingle _ hL (inter_pair_single Q _ _ haL haR)))
      · have haR : a.succ ∈ Q := hRight.mpr (hat.resolve_left (fun h => haL (hLeft.mpr h)))
        have hR' := hMixed _ haR (mem_insert_of_mem (mem_singleton_self _))
        have hc : Q∩G={a.succ} := by
          change Q∩{a.castSucc,a.succ}={a.succ}
          rw [pair_comm a.castSucc]
          exact inter_pair_single Q _ _ haR haL
        exact Or.inr (Or.inl (hSingle _ hR' hc))
  · apply Or.inl
    intro i hi
    apply no_flat_site y hm i
    intro a ha hf
    apply hflat
    have h := mem_errors.mp hi
    exact ⟨a,hf,ha.elim (fun ht=>Or.inl (ht ▸ h)) (fun ht=>Or.inr (ht ▸ h))⟩

private def bandChooseOffset (b r j : ℕ) : ℕ :=
  if j ≤ r then b.choose (r-j) else 0

private theorem bandChooseOffset_succ (b r j : ℕ) :
    bandChooseOffset (b+1) r j=bandChooseOffset b r j+bandChooseOffset b r (j+1) := by
  by_cases h : j < r
  · have hj : j ≤ r := by omega
    have hj' : j+1 ≤ r := by omega
    have he : r-j = (r-(j+1))+1 := by omega
    simp only [bandChooseOffset,if_pos hj,if_pos hj']
    rw [he]
    simpa only [Nat.succ_eq_add_one,Nat.add_comm] using
      (Nat.choose_succ_succ b (r-(j+1)))
  · by_cases he : j=r
    · subst j
      simp [bandChooseOffset]
    · have h0 : ¬ j≤r := by omega
      have h1 : ¬ j+1≤r := by omega
      simp [bandChooseOffset,h0,h1]

private theorem bandChooseOffset_zero (b r : ℕ) : bandChooseOffset b r 0=b.choose r := by
  simp [bandChooseOffset]

/-- Arithmetic for losing one additional transition in the comparison of
the two recovering layers. Negative lower binomial arguments are zero. -/
theorem lower_transition_component_budget_public (N r c e : ℕ)
    (hr : 2 ≤ r) (hc : 1 ≤ c) (hcMax : c ≤ 4*r-2)
    (he : e ≤ 2) (hec : e ≤ c) (hN : 4*r-2+c+2-e ≤ N) :
    let b := 4*r-2-c
    (N-r-2).choose r +
      ((b+e).choose r + (2*c+2-2*e)*bandChooseOffset b r 1 +
        ((2*c-e)*e+c+1-e)*bandChooseOffset b r 2 +
        (c-1)*e*bandChooseOffset b r 3) ≤
      N.choose r+N.choose (r-1) := by
  let b := 4*r-2-c
  let c' := c+1-e
  dsimp only
  change (N-r-2).choose r +
      ((b+e).choose r + (2*c+2-2*e)*bandChooseOffset b r 1 +
        ((2*c-e)*e+c+1-e)*bandChooseOffset b r 2 +
        (c-1)*e*bandChooseOffset b r 3) ≤ _
  have hb : 4*r-1-c'=b+e := by dsimp only [b,c']; omega
  have hC := choose_pay_components N r c' hr (by dsimp only [c']; omega)
    (by dsimp only [c']; omega) (by dsimp only [c']; omega)
  rw [hb] at hC
  have h1 : bandChooseOffset (b+e) r 1 = (b+e).choose (r-1) := by
    rw [bandChooseOffset,if_pos (by omega)]
  have h2 : bandChooseOffset (b+e) r 2 = (b+e).choose (r-2) := by
    rw [bandChooseOffset,if_pos hr]
  rw [←h1,←h2,←bandChooseOffset_zero (b+e+2) r] at hC
  have hcost :
      (b+e).choose r + (2*c+2-2*e)*bandChooseOffset b r 1 +
        ((2*c-e)*e+c+1-e)*bandChooseOffset b r 2 +
        (c-1)*e*bandChooseOffset b r 3 ≤
      bandChooseOffset (b+e+2) r 0 + 2*(c'-1)*bandChooseOffset (b+e) r 1 +
        (c'-1)*bandChooseOffset (b+e) r 2 := by
    interval_cases e
    · have hcp : c'-1=c := by dsimp only [c']; omega
      rw [hcp,←bandChooseOffset_zero (b+0) r]
      simp only [Nat.add_zero,Nat.mul_zero,Nat.sub_zero,bandChooseOffset_succ]
      ring_nf <;> exact le_rfl
    · obtain ⟨t,ht⟩ : ∃ t,c=t+1 := ⟨c-1,by omega⟩
      have hcp : c'-1=t := by dsimp only [c']; omega
      have ha : 2*c+2-2*1=2*t+2 := by omega
      have he' : (2*c-1)*1+c+1-1=3*t+2 := by omega
      have htail : (c-1)*1=t := by omega
      rw [hcp,ha,he',htail,←bandChooseOffset_zero (b+1) r]
      simp only [show b+1+2=((b+1)+1)+1 by omega,bandChooseOffset_succ]
      nlinarith only [Nat.zero_le (bandChooseOffset b r 2),Nat.zero_le (bandChooseOffset b r 3)]
    · obtain ⟨t,ht⟩ : ∃ t,c=t+2 := ⟨c-2,by omega⟩
      have hcp : c'-1=t := by dsimp only [c']; omega
      have ha : 2*c+2-2*2=2*t+2 := by omega
      have he' : (2*c-2)*2+c+1-2=5*t+5 := by omega
      have htail : (c-1)*2=2*t+2 := by omega
      rw [hcp,ha,he',htail,←bandChooseOffset_zero (b+2) r]
      simp only [show b+2=(b+1)+1 by omega,show (b+1+1)+2=((((b+1)+1)+1)+1) by omega,
        bandChooseOffset_succ]
      nlinarith only [Nat.zero_le ((t+1)*bandChooseOffset b r 3),
        Nat.zero_le ((t+1)*bandChooseOffset b r 4)]
  exact (Nat.add_le_add_left hcost _).trans hC

private theorem marked_offset_bound {n : ℕ} (y : Word n) (r : ℕ) (T Q : Finset (Fin n)) :
    (marked y r T Q).card ≤ bandChooseOffset T.card r Q.card := by
  by_cases h : Q.card ≤ r
  · simpa only [bandChooseOffset,if_pos h] using marked_card_le y r T Q
  · rw [bandChooseOffset,if_neg h]
    apply Nat.le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hd,hq,_⟩ := mem_marked.mp hx
    exact h ((card_le_card hq).trans (show (errors x y).card≤r from hd.le))

private theorem marked_from_support {n r : ℕ} (y x : Word n) (T Q : Finset (Fin n))
    (hd : hammingDist x y=r) (h : errors x y \ T=Q) : x ∈ marked y r T Q := by
  rw [←h]
  apply mem_marked.mpr
  exact ⟨hd,sdiff_subset,fun i hi => by
    by_cases ht : i∈T
    · exact mem_union_left _ ht
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,ht⟩)⟩

private theorem pair_diff {m : ℕ} (a : Fin m) : a.castSucc≠a.succ := by
  intro h
  have hv := congrArg Fin.val h
  change a.val=a.val+1 at hv
  omega

theorem lower_bad_card {m r : ℕ} (y : Word (m+1)) (hm : 0 < m)
    (hr : 2≤r) (hy : jumps y=4*r-2) :
    let b := (twoChangeSites y).card
    let c := jumps y-b
    let e := (endChangeSites y).card
    (lowerBad y r).card ≤ (b+e).choose r + (2*c+2-2*e)*bandChooseOffset b r 1 +
      ((2*c-e)*e+c+1-e)*bandChooseOffset b r 2 + (c-1)*e*bandChooseOffset b r 3 := by
  let T := twoChangeSites y
  let E := endChangeSites y
  let S := mixedSites y
  let F := doubleMixedFlats y
  let D := flatEnds y
  let n₀ := marked y r (T∪E) ∅
  let s₁ := S.biUnion (fun j => marked y r T {j})
  let s₂ := (S×ˢE).biUnion (fun p => marked y r T {p.1,p.2})
  let f₂ := F.biUnion (fun a => marked y r T {a.castSucc,a.succ})
  let f₃ := (F×ˢE).biUnion (fun p => marked y r T {p.1.castSucc,p.1.succ,p.2})
  let d₁ := D.biUnion (fun i => marked y r T {i})
  let d₂ := D.biUnion (fun i => marked y r T {i,endNeighbor hm i})
  let b := T.card
  let c := jumps y-b
  let e := E.card
  have hES (i j : Fin (m+1)) (hi : i∈E) (hj : j∈S) : j≠i := by
    intro he
    exact (mem_sdiff.mp hj).2 (he.symm ▸ (mem_inter.mp hi).2)
  have hcover : lowerBad y r ⊆ n₀ ∪ s₁ ∪ s₂ ∪ f₂ ∪ f₃ ∪ d₁ ∪ d₂ := by
    intro x hx
    have hd := (mem_filter.mp hx).2.1
    rcases lower_bad_support y hm hr hy x hx with h|⟨j,hj,h⟩|⟨a,ha,h⟩|⟨i,hi,h⟩
    · simp only [mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (mem_marked.mpr ⟨hd,empty_subset _,by simpa using h⟩))))))
    · rcases h with h|⟨i,hi,h⟩
      · simp only [mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_biUnion.mpr ⟨j,hj,marked_from_support y x T _ hd h⟩))))))
      · simp only [mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_biUnion.mpr ⟨(j,i),mem_product.mpr ⟨hj,hi⟩,marked_from_support y x T _ hd h⟩)))))
    · rcases h with h|⟨i,hi,h⟩
      · simp only [mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr
          (mem_biUnion.mpr ⟨a,ha,marked_from_support y x T _ hd h⟩))))
      · simp only [mem_union]
        exact Or.inl (Or.inl (Or.inr
          (mem_biUnion.mpr ⟨(a,i),mem_product.mpr ⟨ha,hi⟩,marked_from_support y x T _ hd h⟩)))
    · rcases h with h|h
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,marked_from_support y x T _ hd h⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,marked_from_support y x T _ hd h⟩)
  have hN : n₀.card ≤ (b+e).choose r := by
    have h := marked_card_le y r (T∪E) ∅
    rw [card_empty,Nat.sub_zero] at h
    exact h.trans (Nat.choose_le_choose r (card_union_le T E))
  have hS₁ : s₁.card ≤ S.card * bandChooseOffset b r 1 := by
    apply card_biUnion_le_card_mul
    intro j _
    simpa only [card_singleton] using marked_offset_bound y r T {j}
  have hS₂ : s₂.card ≤ (S.card*e) * bandChooseOffset b r 2 := by
    change s₂.card ≤ (S.card*E.card) * bandChooseOffset b r 2
    rw [←card_product]
    apply card_biUnion_le_card_mul
    rintro ⟨j,i⟩ hji
    obtain ⟨hj,hi⟩ := mem_product.mp hji
    simpa only [card_pair (hES i j hi hj)] using marked_offset_bound y r T {j,i}
  have hF₂ : f₂.card ≤ F.card * bandChooseOffset b r 2 := by
    apply card_biUnion_le_card_mul
    intro a _
    simpa only [card_pair (pair_diff a)] using marked_offset_bound y r T {a.castSucc,a.succ}
  have hF₃ : f₃.card ≤ (F.card*e) * bandChooseOffset b r 3 := by
    change f₃.card ≤ (F.card*E.card) * bandChooseOffset b r 3
    rw [←card_product]
    apply card_biUnion_le_card_mul
    rintro ⟨a,i⟩ hai
    obtain ⟨ha,hi⟩ := mem_product.mp hai
    obtain ⟨_,hl,hr'⟩ := (mem_filter.mp ha).2
    have hcard : ({a.castSucc,a.succ,i} : Finset (Fin (m+1))).card=3 := by
      rw [card_insert_of_notMem,card_pair (hES i _ hi hr')]
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨pair_diff a,hES i _ hi hl⟩
    simpa only [hcard] using marked_offset_bound y r T {a.castSucc,a.succ,i}
  have hD₁ : d₁.card ≤ D.card * bandChooseOffset b r 1 := by
    apply card_biUnion_le_card_mul
    intro i _
    simpa only [card_singleton] using marked_offset_bound y r T {i}
  have hD₂ : d₂.card ≤ D.card * bandChooseOffset b r 2 := by
    apply card_biUnion_le_card_mul
    intro i hi
    simpa only [card_pair (endNeighbor_ne hm i (mem_sdiff.mp hi).1)] using
      marked_offset_bound y r T {i,endNeighbor hm i}
  obtain ⟨hc,hbc,hE,hSE,hF,_⟩ := component_parameters y (by omega)
  change 1≤c at hc
  change e≤2 at hE
  change S.card+e=2*c at hSE
  change F.card≤c-1 at hF
  have hD : D.card=2-e := by
    have hcard : (physicalEnds m).card=2 := card_pair (fun h => by
      have hh := congrArg Fin.val h
      simp at hh
      omega)
    unfold D flatEnds
    rw [card_sdiff_of_subset (show endChangeSites y ⊆ physicalEnds m from inter_subset_right),hcard]
  have hsum : (lowerBad y r).card ≤ n₀.card+s₁.card+s₂.card+f₂.card+f₃.card+d₁.card+d₂.card := by
    calc
      _ ≤ (n₀ ∪ s₁ ∪ s₂ ∪ f₂ ∪ f₃ ∪ d₁ ∪ d₂).card := card_le_card hcover
      _ ≤ _ := by
        have h₁ := card_union_le n₀ s₁
        have h₂ := card_union_le (n₀∪s₁) s₂
        have h₃ := card_union_le (n₀∪s₁∪s₂) f₂
        have h₄ := card_union_le (n₀∪s₁∪s₂∪f₂) f₃
        have h₅ := card_union_le (n₀∪s₁∪s₂∪f₂∪f₃) d₁
        have h₆ := card_union_le (n₀∪s₁∪s₂∪f₂∪f₃∪d₁) d₂
        omega
  change (lowerBad y r).card ≤ _
  have hcoeff₁ : S.card+D.card=2*c+2-2*e := by rw [hD]; omega
  have hcoeff₂ : S.card*e+F.card+D.card≤(2*c-e)*e+c+1-e := by
    rw [show S.card=2*c-e by omega,hD]
    have hlim : e≤2 := hE
    omega
  have hcoeff₃ : F.card*e≤(c-1)*e := Nat.mul_le_mul_right _ hF
  let A₁ := bandChooseOffset b r 1
  let A₂ := bandChooseOffset b r 2
  let A₃ := bandChooseOffset b r 3
  have hcost₁ := Nat.mul_le_mul_right A₁ hcoeff₁.le
  have hcost₂ := Nat.mul_le_mul_right A₂ hcoeff₂
  have hcost₃ := Nat.mul_le_mul_right A₃ hcoeff₃
  simp only [Nat.add_mul] at hcost₁ hcost₂
  change (lowerBad y r).card ≤ (b+e).choose r + (2*c+2-2*e)*A₁ +
    ((2*c-e)*e+c+1-e)*A₂ + (c-1)*e*A₃
  dsimp only [A₁,A₂,A₃] at hcost₁ hcost₂ hcost₃ ⊢
  omega

theorem lower_outer_shell_bound {m r : ℕ} (y : Word (m+1)) (hr : 2≤r)
    (hy : jumps y=4*r-2) (hf : ∃ a : Fin m, y a.castSucc=y a.succ) :
    (lowerBad y r).card+((m+1)-r-2).choose r ≤ (m+1).choose r+(m+1).choose (r-1) := by
  have hm : 0 < m := by obtain ⟨i,_⟩ := hf; have := i.isLt; omega
  let b := (twoChangeSites y).card
  let c := jumps y-b
  let e := (endChangeSites y).card
  obtain ⟨hc,hbc,hE,_,_,_⟩ := component_parameters y (by omega)
  change 1≤c at hc
  change b+c=jumps y at hbc
  have hL := component_length_with_ends y hm (by omega)
  have hec := end_changes_le_component_count y (by omega) hf
  change jumps y+c+2-e ≤ m+1 at hL
  change e≤c at hec
  have h := lower_transition_component_budget_public (m+1) r c e hr hc
    (by dsimp only [c]; omega) hE hec (by omega)
  have hc' := lower_bad_card y hm hr hy
  have hb : 4*r-2-c=b := by omega
  dsimp only at h
  rw [hb] at h
  exact (Nat.add_le_add_right hc' _).trans (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h)

/-- One additional unit of transition deficit is recoverable when an inner
shell word near the transition cutoff keeps the two exterior bits equal. -/
theorem lower_two_layer_benchmark {m d : ℕ} (y : Word (m+1))
    (left right : Word (m+1) → Option Bool) (hd : 4≤d)
    (hy : jumps y=4*d-10) (hf : ∃ a : Fin m, y a.castSucc=y a.succ)
    (hrec : ∀ x : Word (m+1), hammingDist x y = d-3 → jumps x ≤ 2*d-3 →
      oneJump (left x) (right x) true (jumps x) = jumps x+2) :
    ((m+1)-d).choose (d-2) ≤
      ∑ x : Word (m+1), lowResidual (left x) (right x) (jumps x) (hammingDist x y) (2*d-3) d := by
  let r := d-2
  have hr : 2≤r := by dsimp [r]; omega
  have hJ : jumps y=4*r-2 := by dsimp [r]; omega
  let A := univ.filter (fun x : Word (m+1) => hammingDist x y=r)
  let W := A.filter (fun x => 2*r+1<jumps x)
  let L := univ.filter (fun x : Word (m+1) => hammingDist x y=r-1)
  have hA : A.card=(m+1).choose r := hamming_sphere_choose y r
  have hL : L.card=(m+1).choose (r-1) := hamming_sphere_choose y (r-1)
  have hcover : W.card+(lowerBad y r).card=A.card := by
    unfold W lowerBad
    simpa only [A,filter_filter,not_lt] using
      card_filter_add_card_filter_not (s:=A) (fun x => 2*r+1<jumps x)
  have hdisj : Disjoint L W := by
    apply disjoint_left.mpr
    intro x hx hw
    simp only [L,mem_filter,mem_univ,true_and] at hx
    simp only [W,A,mem_filter,mem_univ,true_and] at hw
    omega
  have hs : (L∪W).card ≤ ∑ x : Word (m+1),
      lowResidual (left x) (right x) (jumps x) (hammingDist x y) (2*d-3) d := by
    have hU : univ.filter (fun x => x ∈ L∪W)=L∪W := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
    rw [←hU,card_filter]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ L∪W
    · rw [if_pos hx]
      have hgood : hammingDist x y+2≤d ∧
          2*d-3<oneJump (left x) (right x) true (jumps x) := by
        rcases mem_union.mp hx with h|h
        · simp only [L,mem_filter,mem_univ,true_and] at h
          have hbound := transition_distance_bound x y
          have hrEq : r=d-2 := rfl
          refine ⟨by omega,?_⟩
          by_cases hj : jumps x≤2*d-3
          · rw [hrec x (by omega) hj]
            omega
          · unfold oneJump
            omega
        · simp only [W,A,mem_filter,mem_univ,true_and] at h
          have hrEq : r=d-2 := rfl
          refine ⟨by omega,?_⟩
          unfold oneJump
          omega
      simp [lowResidual,indicator,hgood]
    · simp [hx]
  rw [card_union_of_disjoint hdisj,hL] at hs
  have hp := lower_outer_shell_bound y hr hJ hf
  have hdiff : (m+1)-r-2=(m+1)-d := by dsimp [r]; omega
  rw [hdiff] at hp
  change ((m+1)-d).choose r ≤ _
  omega

private theorem equal_bit_score (a b : Bool) (j e k d : ℕ) :
    lowResidual (some false) (some (a != b)) j e k d ≤
      lowResidual (some a) (some b) j e k d +
      boundaryResidual (some a) (some b) j e k d := by
  cases a <;> cases b <;>
    simp [lowResidual,boundaryResidual,oneJump,oneDelta,exteriorEdge,edge,indicator] <;>
    split_ifs <;> omega

theorem interior_equal_one_lower_residual {p q d : ℕ} (y : Sides p q)
    (hd : 4≤d) (hy : y.1 (Fin.last p) = y.2 0)
    (hj : jumps (glue y)=4*d-10) :
    (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let bitL (z : Word n) := isOne ((E.symm z).1 (Fin.last p))
  let bitR (z : Word n) := isOne ((E.symm z).2 0)
  let f (z : Word n) :=
    lowResidual (some false) (some (bitL z != bitR z)) (jumps z)
      (hammingDist z (glue y)) (2*d-3) d
  let a : Fin ((p+1)+q) := ⟨p,by omega⟩
  have h₀ : a.castSucc = (Fin.last p).castAdd (q+1) := Fin.ext rfl
  have h₁ : a.succ = (0 : Fin (q+1)).natAdd (p+1) := Fin.ext rfl
  have hf : glue y a.castSucc = glue y a.succ := by
    rw [h₀,h₁,glue,Fin.append_left,Fin.append_right]
    exact hy
  have H : (n-d).choose (d-2) ≤ ∑ z : Word n, f z :=
    lower_two_layer_benchmark (m:=(p+1)+q) (glue y)
      (fun _ => some false) (fun z => some (bitL z != bitR z)) hd hj ⟨a,hf⟩ (by
        intro z hz hJ
        have hev : z a.castSucc = glue y a.castSucc ∧ z a.succ = glue y a.succ := by
          by_contra hh
          have hp := HammingLocal.touched_flat_edge_penalty z (glue y) a hf (not_and_or.mp hh)
          omega
        have he := hev.1.trans (hf.trans hev.2.symm)
        rw [h₀,h₁,← E.apply_symm_apply z] at he
        change Fin.append (E.symm z).1 (E.symm z).2 _ = Fin.append (E.symm z).1 (E.symm z).2 _ at he
        simp only [Fin.append_left,Fin.append_right] at he
        have hb : bitL z=bitR z := congrArg isOne he
        rw [hb]
        simp [oneJump,oneDelta,exteriorEdge,edge])
  calc
    _ ≤ ∑ z : Word n, f z := H
    _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
    _ ≤ interiorResidual y (2*d-3) d := by
      apply sum_le_sum
      intro x _
      have he : E x=glue x := rfl
      unfold f bitL bitR
      simp only [E.symm_apply_apply]
      rw [he]
      exact equal_bit_score _ _ _ _ _ _

theorem interior_equal_one_lower_comparison {p q d : ℕ} (y : Sides p q)
    (hd : 4≤d) (hn : d ≤ (p+1)+(q+1))
    (hy : y.1 (Fin.last p) = y.2 0) (hj : jumps (glue y)=4*d-10) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hY := interior_deletion_exact (k:=2*d-3) (d:=d) y (by omega) (by omega)
  have hR := interior_equal_one_lower_residual y hd hy hj
  have hr : 2*d-3-2=2*(d-1)-3 := by omega
  rw [hr] at hY
  let m := p+1+q
  have h₀ : m+1=(p+1)+(q+1) := by dsimp [m]; omega
  have h₁ : m+2=(p+1)+1+(q+1) := by dsimp [m]; omega
  have h₂ : m+3=(p+1)+2+(q+1) := by dsimp [m]; omega
  have hC := constant_endpoint_binomial m d (by omega) (h₀.symm ▸ hn)
  rw [h₂,h₁,h₀] at hC
  omega

/-- At the lower high-transition threshold, the two recovery layers together
cover the benchmark as long as the cut neighbours have equal bits. -/
theorem interior_equal_lower_residual {p q d : ℕ} (y : Sides p q)
    (hd : 4 ≤ d) (hy : y.1 (Fin.last p) = y.2 0)
    (hj : 4*d-9 ≤ jumps (glue y)) :
    (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let bitL (z : Word n) := isOne ((E.symm z).1 (Fin.last p))
  let bitR (z : Word n) := isOne ((E.symm z).2 0)
  let f (z : Word n) :=
    lowResidual (some false) (some (bitL z != bitR z)) (jumps z)
      (hammingDist z (glue y)) (2*d-3) d
  have H : (n-d).choose (d-2) ≤ ∑ z : Word n, f z :=
    recovered_inner_deletion_benchmark (m:=(p+1)+q) (glue y)
      (fun _ => some false) (fun z => some (bitL z != bitR z)) hd hj (by
        intro z hz hJ
        let a : Fin ((p+1)+q) := ⟨p,by omega⟩
        have h₀ : a.castSucc = (Fin.last p).castAdd (q+1) := Fin.ext rfl
        have h₁ : a.succ = (0 : Fin (q+1)).natAdd (p+1) := Fin.ext rfl
        have hf : glue y a.castSucc = glue y a.succ := by
          rw [h₀,h₁,glue,Fin.append_left,Fin.append_right]
          exact hy
        have hev : z a.castSucc = glue y a.castSucc ∧ z a.succ = glue y a.succ := by
          by_contra hh
          have hp := HammingLocal.touched_flat_edge_penalty z (glue y) a hf (not_and_or.mp hh)
          omega
        have he := hev.1.trans (hf.trans hev.2.symm)
        rw [h₀,h₁,← E.apply_symm_apply z] at he
        change Fin.append (E.symm z).1 (E.symm z).2 _ = Fin.append (E.symm z).1 (E.symm z).2 _ at he
        simp only [Fin.append_left,Fin.append_right] at he
        have hb : bitL z=bitR z := congrArg isOne he
        rw [hb]
        simp [oneJump,oneDelta,exteriorEdge,edge,hJ])
  calc
    _ ≤ ∑ z : Word n, f z := H
    _ = ∑ x : Sides p q, f (E x) := (E.sum_comp f).symm
    _ ≤ interiorResidual y (2*d-3) d := by
      apply sum_le_sum
      intro x _
      have he : E x=glue x := rfl
      unfold f bitL bitR
      simp only [E.symm_apply_apply]
      rw [he]
      exact equal_bit_score _ _ _ _ _ _

theorem interior_equal_lower_comparison {p q d : ℕ} (y : Sides p q)
    (hd : 4 ≤ d) (hn : d ≤ (p+1)+(q+1))
    (hy : y.1 (Fin.last p) = y.2 0) (hj : 4*d-9 ≤ jumps (glue y)) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hY := interior_deletion_exact (k:=2*d-3) (d:=d) y (by omega) (by omega)
  have hR := interior_equal_lower_residual y hd hy hj
  have hr : 2*d-3-2=2*(d-1)-3 := by omega
  rw [hr] at hY
  let m := p+1+q
  have h₀ : m+1=(p+1)+(q+1) := by dsimp [m]; omega
  have h₁ : m+2=(p+1)+1+(q+1) := by dsimp [m]; omega
  have h₂ : m+3=(p+1)+2+(q+1) := by dsimp [m]; omega
  have hC := constant_endpoint_binomial m d (by omega) (h₀.symm ▸ hn)
  rw [h₂,h₁,h₀] at hC
  omega

/-- The boundary layer also recovers the lower high-transition case
when the shortened endpoint bit differs from the deleted pair. -/
theorem terminal_lower_comparison {m d : ℕ} (y : Word (m+1))
    (hd : 4 ≤ d) (hm : d ≤ m+1) (hj : 4*d-9 ≤ jumps y) :
    outsideBall (m+2) (2*d-3) d (oneEndpoint y) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) y +
      outsideBall (m+3) (2*d-3) d (fun _=>0) ≤
    outsideBall (m+3) (2*d-3) d (twoEndpoint y) +
      outsideBall (m+2) (2*d-3) d (fun _=>0) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hs := recovered_inner_deletion_benchmark y
    (fun _ => some false) (fun _ => none) hd hj (by
      intro x hD hJ
      simp [oneJump,oneDelta,exteriorEdge,edge,hJ])
  let actual (x : Word (m+1)) := some (isOne (x (Fin.last m)))
  have hc : ((m+1)-d).choose (d-2) ≤
      ∑ x : Word (m+1),
        (lowResidual (actual x) none (jumps x) (hammingDist x y) (2*d-3) d +
        boundaryResidual (actual x) none (jumps x) (hammingDist x y) (2*d-3) d) := by
    apply hs.trans (sum_le_sum ?_)
    intro x hx
    have score (a : Bool) (j e k d : ℕ) :
        lowResidual (some false) none j e k d ≤
          lowResidual (some a) none j e k d + boundaryResidual (some a) none j e k d := by
      cases a <;>
        simp [lowResidual,boundaryResidual,oneJump,oneDelta,exteriorEdge,edge,indicator] <;>
        split_ifs <;> omega
    exact score _ _ _ _ _
  rw [sum_add_distrib] at hc
  have he := endpoint_deletion_exact (k:=2*d-3) (d:=d) y (by omega) (by omega)
  have hb := constant_endpoint_binomial m d (by omega) hm
  rw [show 2*d-3-2=2*(d-1)-3 by omega] at he
  dsimp [actual] at hc
  omega

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

private def shiftedReverse (n : ℕ) (a : Fin 2) : Word n ≃ Word n :=
  (reverseWord n).trans
    ⟨fun x i => x i+a, fun x i => x i-a, by intro x; funext i; simp,
      by intro x; funext i; simp⟩

private theorem shiftedReverse_jumps {n : ℕ} (a : Fin 2) (x : Word (n+1)) :
    jumps (shiftedReverse (n+1) a x)=jumps x := by
  rw [←reversal_jumps x]
  unfold jumps
  have hs (b c : Fin 2) : b+a≠c+a ↔ b≠c :=
    ⟨fun h e => h (congrArg (·+a) e),fun h e => h (add_right_cancel e)⟩
  simp only [shiftedReverse,Equiv.trans_apply,Equiv.coe_fn_mk,hs]

private theorem shiftedReverse_distance {n : ℕ} (a : Fin 2) (x : Word (n+1)) :
    hammingDist (shiftedReverse (n+1) a x) (fun _=>a)=hammingDist x (fun _=>0) := by
  have he := hammingDist_comp (x:=reverseWord (n+1) x)
    (y:=reverseWord (n+1) (fun _ : Fin (n+1) => (0 : Fin 2))) (fun _ t=>t+a)
    (fun _ _ _ h=>add_right_cancel h)
  have hRev := reversal_distance_const x (0 : Fin 2)
  change hammingDist (shiftedReverse (n+1) a x) (fun _=>0+a) =
    hammingDist (reverseWord (n+1) x) (fun _=>0) at he
  simpa only [zero_add] using he.trans hRev

private theorem block_reflection_cutoff {p q k : ℕ} (hk : k%2=1) (a b : Fin 2) (hab : a≠b)
    (x : Word (p+1)) (z : Word (q+1)) :
    k < jumps (Fin.append x z) ↔
      k < jumps (Fin.append (shiftedReverse (p+1) a x) (shiftedReverse (q+1) b z)) := by
  rw [jumps_append,jumps_append,shiftedReverse_jumps,shiftedReverse_jumps]
  have hp := jumps_mod_two x
  have hq := jumps_mod_two z
  have hL : shiftedReverse (p+1) a x (Fin.last p)=x 0+a := by
    change x (Fin.last p).rev+a=x 0+a
    rw [Fin.rev_last]
  have hR : shiftedReverse (q+1) b z 0=z (Fin.last q)+b := by
    change z (0 : Fin (q+1)).rev+b=z (Fin.last q)+b
    rw [Fin.rev_zero]
  rw [hL,hR]
  by_cases hs : jumps x+jumps z=k
  · generalize x 0 = u at *
    generalize x (Fin.last p) = v at *
    generalize z 0 = w at *
    generalize z (Fin.last q) = t at *
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;>
      fin_cases a <;> fin_cases b <;> simp_all <;> omega
  · split_ifs <;> omega

/-- For odd cutoff, reversing each nonempty constant block separately and
then adding the centre preserves the path cutoff and the distance. -/
private theorem outsideBall_two_blocks_odd {p q k d : ℕ} (hk : k%2=1) (a b : Fin 2) (hab : a≠b) :
    outsideBall ((p+1)+(q+1)) k d
      (Fin.append (fun _ : Fin (p+1) => a) (fun _ : Fin (q+1) => b)) =
    outsideBall ((p+1)+(q+1)) k d (fun _=>0) := by
  let A := appendChoice (p+1) (q+1)
  let R := (Equiv.prodCongr (shiftedReverse (p+1) a) (shiftedReverse (q+1) b))
  let E := A.symm.trans (R.trans A)
  symm
  unfold outsideBall
  apply card_equiv E
  intro x
  have hE := A.apply_symm_apply x
  let u := (A.symm x).1
  let v := (A.symm x).2
  have hx : x=Fin.append u v := hE.symm
  have hx' : E x=Fin.append (shiftedReverse (p+1) a u) (shiftedReverse (q+1) b v) := rfl
  simp only [mem_filter,mem_univ,true_and]
  have h0 : (fun _ : Fin (p+1+(q+1))=> (0 : Fin 2)) =
      Fin.append (fun _ : Fin (p+1)=>0) (fun _ : Fin (q+1)=>0) := by
    funext i
    refine Fin.addCases (fun t=>?_) (fun t=>?_) i <;> simp
  conv_lhs => rw [hx,h0]
  rw [hx',hamming_append,hamming_append,shiftedReverse_distance,shiftedReverse_distance]
  exact and_congr_right (fun _=>block_reflection_cutoff hk a b hab u v)

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

private theorem three_run_budget (N r : ℕ) (hr : 23 ≤ r) (hn : N ≤ 12*r) :
    (N-r-2).choose r ≤ (N-r-1).choose (r-3) * (r-1).choose 3 := by
  let B := N-r-2
  have h (i : ℕ) (hi : r-3 ≤ i) : B.choose (i+1) ≤ 11*B.choose i := by
    apply Nat.le_of_mul_le_mul_right (c:=i+1) _ (by omega)
    rw [Nat.choose_succ_right_eq,show 11*B.choose i*(i+1)=B.choose i*(11*(i+1)) by ring]
    apply Nat.mul_le_mul_left
    dsimp [B]
    omega
  have h1 := h (r-3) (by omega)
  rw [show r-3+1=r-2 by omega] at h1
  have h2 := h (r-2) (by omega)
  rw [show r-2+1=r-1 by omega] at h2
  have h3 := h (r-1) (by omega)
  rw [show r-1+1=r by omega] at h3
  have h4 := Nat.choose_le_choose (r-3) (show B ≤ N-r-1 by dsimp [B]; omega)
  have h5 : 1331 ≤ (r-1).choose 3 :=
    (show 1331 ≤ (22:ℕ).choose 3 by decide).trans (Nat.choose_le_choose 3 (by omega))
  exact (show B.choose r ≤ 1331*B.choose (r-3) by omega).trans (by
    simpa only [Nat.mul_comm 1331] using Nat.mul_le_mul h4 h5)

private theorem jumps_shift_lower {m : ℕ} (y e : Word (m+1)) :
    jumps y ≤ jumps (fun i => e i+y i) + jumps e := by
  rw [adjacent_sum,adjacent_sum,adjacent_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have localBound (a b c d : Fin 2) :
      (if c≠d then 1 else 0 : ℕ) ≤
        (if a+c≠b+d then 1 else 0)+(if a≠b then 1 else 0) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  exact localBound _ _ _ _

private theorem run_class_shell {m r : ℕ} (y : Word (m+1)) (hr : 23 ≤ r)
    (hN : m+1 ≤ 12*r) (hJ : 4*r-4 ≤ jumps y) :
    (m+1-r-2).choose r ≤ outsideBall (m+1) (2*r+1) r y := by
  have hm := card_le_card (subset_univ (changeEdges y))
  rw [changeEdges_card,card_univ,Fintype.card_fin] at hm
  let E : Word (m+1) ≃ Word (m+1) :=
    ⟨fun e i => e i+y i, fun x i => x i-y i,
      by intro x; funext i; simp, by intro x; funext i; simp⟩
  let Q := univ.filter (fun x : Word (m+1) =>
    x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x+1=(r-2)+(r-3))
  have hQ : Q.card=(m+1-r-1).choose (r-3)*(r-1).choose 3 := by
    have h := card_project_run_class m (m+1-r) r (r-2) (r-3) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    change Q.card=_ at h
    rw [show r-2-1=r-3 by omega,show r-3-1=r-4 by omega,
      show (r-1).choose (r-4)=(r-1).choose 3 from by
        rw [← Nat.choose_symm (show r-4 ≤ r-1 by omega)]
        congr 1
        omega] at h
    exact h
  apply (three_run_budget (m+1) r hr hN).trans
  rw [←hQ]
  unfold outsideBall
  refine card_le_card_of_injOn E (fun x hx => ?_) E.injective.injOn
  obtain ⟨_,hh,hj⟩ := (mem_filter.mp hx).2
  have he := hammingDist_comp (x:=x) (y:=fun _ => (0:Fin 2))
    (fun i b => b+y i) (fun _ _ _ h => add_right_cancel h)
  have hdist : hammingDist (E x) y = r := by
    simpa only [E,Equiv.coe_fn_mk,zero_add,hh] using he
  have hj' : jumps y ≤ jumps (E x)+jumps x := jumps_shift_lower y x
  exact mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩

private theorem choose_add_upper (B t q : ℕ) :
    (B+t).choose (q+1) ≤ B.choose (q+1)+t*(B+t-1).choose q := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show B+(t+1)=B+t+1 by omega,Nat.choose_succ_succ]
    have h := Nat.choose_le_choose q (show B+t-1 ≤ B+t by omega)
    have hh := Nat.mul_le_mul_left t h
    change (B+t).choose q+(B+t).choose (q+1) ≤
      B.choose (q+1)+(t+1)*(B+(t+1)-1).choose q
    rw [show B+(t+1)-1=B+t by omega,Nat.add_mul,Nat.one_mul]
    omega

private theorem sparse_error_budget (N r j : ℕ) (hr : 2 ≤ r)
    (hN : r+3+8*j*j*r+2*r*r ≤ N) :
    4*j*j*(N-2).choose (r-2) ≤ (N-r-2).choose (r-1) := by
  let B := N-r-2
  have hShift : (N-2).choose (r-2) ≤ 2*B.choose (r-2) := by
    by_cases hr2 : r=2
    · simp [hr2]
    let k := r-2
    have hk : 1 ≤ k := by dsimp [k]; omega
    let A := (N-2).choose k
    let P := (N-3).choose (k-1)
    have hUp := choose_add_upper B r (k-1)
    rw [show k-1+1=k by omega,show B+r=N-2 by dsimp [B]; omega,
      show N-2-1=N-3 by omega] at hUp
    change A ≤ B.choose k+r*P at hUp
    have hRel := Nat.add_one_mul_choose_eq (N-3) (k-1)
    rw [show N-3+1=N-2 by omega,show k-1+1=k by omega] at hRel
    change (N-2)*P=A*k at hRel
    have hK : 2*r*k ≤ N-2 := by
      have h1 := Nat.mul_le_mul_left (2*r) (show k≤r by dsimp [k]; omega)
      have h2 : 2*r*r ≤ N-2 := by omega
      exact h1.trans h2
    have hCost : 2*(r*P) ≤ A := by
      apply Nat.le_of_mul_le_mul_left (c:=N-2) _ (by omega)
      calc
        _ = 2*r*((N-2)*P) := by ring
        _ = A*(2*r*k) := by rw [hRel]; ring
        _ ≤ (N-2)*A := by rw [Nat.mul_comm (N-2) A]; exact Nat.mul_le_mul_left _ hK
    change A ≤ 2*B.choose k
    omega
  have hPay : 8*j*j*B.choose (r-2) ≤ B.choose (r-1) := by
    have h := Nat.choose_succ_right_eq B (r-2)
    rw [show r-2+1=r-1 by omega] at h
    apply Nat.le_of_mul_le_mul_right (c:=r-1) _ (by omega)
    rw [h,show 8*j*j*B.choose (r-2)*(r-1)=B.choose (r-2)*(8*j*j*(r-1)) by ring]
    apply Nat.mul_le_mul_left
    have hh := Nat.mul_le_mul_left (8*j*j) (show r-1≤r by omega)
    have hextra := Nat.mul_le_mul_left (2*r) (show 1≤r by omega)
    rw [Nat.mul_one] at hextra
    dsimp [B]
    omega
  exact (Nat.mul_le_mul_left (4*j*j) hShift).trans (by simpa only [show 4*j*j* (2*B.choose (r-2))=8*j*j*B.choose (r-2) by ring] using hPay)

private theorem hit_bound {m : ℕ} (e y : Word (m+1)) :
    #{i : Fin m | y i.castSucc≠y i.succ ∧ e i.castSucc≠e i.succ} ≤
      2 * (((leftChanges y ∪ rightChanges y).filter fun i => e i ≠ 0).card) := by
  let L := (changeEdges y).filter fun i => e i.castSucc ≠ 0
  let R := (changeEdges y).filter fun i => e i.succ ≠ 0
  let T := (leftChanges y∪rightChanges y).filter fun i => e i≠0
  have hs : ((univ : Finset (Fin m)).filter fun i =>
      y i.castSucc≠y i.succ ∧ e i.castSucc≠e i.succ) ⊆ L∪R := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have he : i∈changeEdges y := mem_filter.mpr ⟨mem_univ _,hh.1⟩
    by_cases h : e i.castSucc=0
    · exact mem_union_right _ (mem_filter.mpr ⟨he,fun h' => hh.2 (h.trans h'.symm)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
  have part (f : Fin m ↪ Fin (m+1)) (hf : (changeEdges y).map f ⊆ leftChanges y∪rightChanges y) :
      ((changeEdges y).filter fun i => e (f i) ≠ 0).card ≤ T.card := by
    rw [←card_map f]
    apply card_le_card
    rintro i hi
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨hy,hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hf (mem_map.mpr ⟨a,hy,rfl⟩),hb⟩
  have hl : L.card ≤ T.card := part (Fin.castSuccEmb (n:=m)) subset_union_right
  have hr : R.card ≤ T.card := part (Fin.succEmb m) subset_union_left
  have h := (card_le_card hs).trans (card_union_le L R)
  change _ ≤ 2*T.card
  omega

private theorem long_sparse_shell {m r : ℕ} (y : Word (m+1)) (hr : 2 ≤ r) (hJ : 6 ≤ jumps y)
    (hN : r+3+8*jumps y*jumps y*r+2*r*r ≤ m+1) :
    (m+1-r-2).choose r ≤ outsideBall (m+1) (2*r+1) r y := by
  classical
  let N := m+1
  let E : Word N ≃ Word N :=
    ⟨fun e i=>e i+y i, fun x i=>x i-y i,
      by intro x; funext i; simp, by intro x; funext i; simp⟩
  let S := leftChanges y∪rightChanges y
  let Q := univ.filter fun x : Word N =>
    x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x+1=(r+1)+r
  let good := Q.filter fun x => 2*r+1 < jumps (E x)
  let bad := Q.filter fun x => ¬ 2*r+1 < jumps (E x)
  have hQ : Q.card=(N-r-1).choose r := by
    have h := card_project_run_class m (N-r) r (r+1) r 0
      (by dsimp [N]; omega) (by dsimp [N]; omega) (by omega) (by omega) (by omega) (Or.inr rfl)
    change Q.card = _ at h
    simpa only [Nat.add_sub_cancel,Nat.choose_self,Nat.mul_one] using h
  have hBoth : good.card+bad.card=Q.card := card_filter_add_card_filter_not _
  let pairs := (S ×ˢ S).filter fun p => p.1≠p.2
  let P (p : Fin N × Fin N) : Finset (Fin N) := {p.1,p.2}
  let F (p : Fin N × Fin N) := marked (fun _ => 0) r (univ \ P p) (P p)
  have hBad : bad ⊆ pairs.biUnion F := by
    intro x hx
    obtain ⟨hxQ,hxB⟩ := mem_filter.mp hx
    obtain ⟨_,hD,hJx⟩ := (mem_filter.mp hxQ).2
    have hCost := edge_cost (changeEdges y) y x
      (fun i => by simp [changeEdges])
    rw [changeEdges_card] at hCost
    have hhit : (∑ i : Fin m, if i∈changeEdges y ∧ x i.castSucc≠x i.succ then 1 else 0) =
        #{i : Fin m | y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ} := by
      rw [card_filter]
      simp [changeEdges]
    rw [hhit] at hCost
    change jumps (E x) + _ = _ at hCost
    have hBound := hit_bound x y
    let T := S.filter fun i => x i≠0
    change _ ≤ 2*T.card at hBound
    have hTwo : 2 ≤ T.card := by omega
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1<T.card)
    obtain ⟨hiS,hi0⟩ := mem_filter.mp hi
    obtain ⟨hjS,hj0⟩ := mem_filter.mp hj
    refine mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hiS,hjS⟩,hij⟩,?_⟩
    apply mem_marked.mpr
    refine ⟨hD,?_,?_⟩
    · intro k hk
      apply mem_errors.mpr
      rcases mem_insert.mp hk with rfl|h
      · exact hi0
      · rw [mem_singleton.mp h]
        exact hj0
    · rw [sdiff_union_self_eq_union]
      exact (subset_univ _).trans subset_union_left
  have hF (p : Fin N × Fin N) (hp : p∈pairs) : (F p).card ≤ (N-2).choose (r-2) := by
    have hn := (mem_filter.mp hp).2
    have h := marked_card_le (fun _ => 0) r (univ \ P p) (P p)
    have hp2 : (P p).card=2 := card_pair hn
    simpa only [F,card_sdiff_of_subset (subset_univ _),hp2,card_univ,Fintype.card_fin] using h
  have hS : S.card ≤ 2*jumps y := by
    have h := card_union_le (leftChanges y) (rightChanges y)
    simpa [S,leftChanges,rightChanges,changeEdges_card,two_mul] using h
  have hPairs : pairs.card ≤ 4*jumps y*jumps y := by
    calc
      _ ≤ (S ×ˢ S).card := card_le_card (filter_subset _ _)
      _ = S.card*S.card := card_product _ _
      _ ≤ (2*jumps y)*(2*jumps y) := Nat.mul_le_mul hS hS
      _ = _ := by ring
  have hU : (pairs.biUnion F).card ≤ pairs.card*(N-2).choose (r-2) := by
    apply card_biUnion_le_card_mul
    exact hF
  have hCount : bad.card ≤ 4*jumps y*jumps y*(N-2).choose (r-2) :=
    (card_le_card hBad).trans (hU.trans (Nat.mul_le_mul_right _ hPairs))
  have hPas : (N-r-1).choose r=(N-r-2).choose r+(N-r-2).choose (r-1) := by
    have h := Nat.choose_succ_succ (N-r-2) (r-1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      show N-r-2+1=N-r-1 by dsimp [N]; omega,show r-1+1=r by omega] at h
    exact h.trans (Nat.add_comm _ _)
  have hBudget := sparse_error_budget N r (jumps y) hr hN
  have hEnough : (N-r-2).choose r ≤ good.card := by omega
  apply hEnough.trans
  unfold outsideBall
  refine card_le_card_of_injOn E (fun x hx => ?_) E.injective.injOn
  obtain ⟨hxQ,hxj⟩ := mem_filter.mp hx
  have hd : hammingDist x (fun _ : Fin N => (0:Fin 2)) = r := (mem_filter.mp hxQ).2.2.1
  have he := hammingDist_comp (x:=x) (y:=fun _ => (0:Fin 2))
    (fun i b => b+y i) (fun _ _ _ h => add_right_cancel h)
  have hdist : hammingDist (E x) y = r := by
    simpa only [E,Equiv.coe_fn_mk,zero_add] using he.trans hd
  exact mem_filter.mpr ⟨mem_univ _,hdist.le,hxj⟩

private def sparseLength (r j : ℕ) : ℕ := r+3+8*j*j*r+2*r*r

private def longSparseCenter (n d j : ℕ) : Prop := 8 ≤ j ∧ sparseLength (d-2) j+2 ≤ n

private def largeShell (N d J : ℕ) : Prop :=
  (25 ≤ d ∧ N ≤ 12*(d-2) ∧ 4*(d-2)-4 ≤ J) ∨ (6 ≤ J ∧ sparseLength (d-2) J ≤ N)

private theorem largeShell_after_cut {N d J j : ℕ}
    (h : (25 ≤ d ∧ N ≤ 12*(d-2) ∧ 4*d-10 ≤ J) ∨ (8 ≤ J ∧ sparseLength (d-2) J+2 ≤ N))
    (hl : J ≤ j+2) (hu : j ≤ J) :
    largeShell (N-2) d j := by
  rcases h with ⟨hd,hn,hj⟩|⟨hj,hn⟩
  · exact Or.inl ⟨hd,by omega,by omega⟩
  · have hm := Nat.mul_le_mul_right (d-2) (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hu) hu)
    right
    refine ⟨by omega,?_⟩
    unfold sparseLength at hn ⊢
    omega

private theorem large_low_budget {m d : ℕ} (y : Word (m+1))
    (left right : Word (m+1) → Option Bool) (hd : 4 ≤ d)
    (hJ : largeShell (m+1) d (jumps y)) :
    (m+1-d).choose (d-2) ≤
      ∑ x : Word (m+1), lowResidual (left x) (right x) (jumps x) (hammingDist x y) (2*d-3) d := by
  have h : (m+1-(d-2)-2).choose (d-2) ≤ outsideBall (m+1) (2*(d-2)+1) (d-2) y := by
    rcases hJ with ⟨hD,hn,hj⟩|⟨hj,hn⟩
    · exact run_class_shell y (by omega) hn hj
    · exact long_sparse_shell y (by omega) hj hn
  rw [show m+1-(d-2)-2=m+1-d by omega,show 2*(d-2)+1=2*d-3 by omega] at h
  refine h.trans ?_
  unfold outsideBall
  rw [card_filter]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · have he : hammingDist x y+2 ≤ d := by have := hx.1; omega
    have hj : 2*d-3<oneJump (left x) (right x) true (jumps x) := by
      unfold oneJump
      have := hx.2
      omega
    simp [lowResidual,indicator,he,hj]
  · exact Nat.zero_le _

private theorem interior_third_large_comparison {p q d : ℕ} (y : Sides p q)
    (hd : 4 ≤ d) (hn : d ≤ (p+1)+(q+1))
    (hJ : largeShell ((p+1)+(q+1)) d (jumps (glue y))) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  let m := p+1+q
  let n := (p+1)+(q+1)
  let E : Sides p q ≃ Word n := appendChoice (p+1) (q+1)
  let f (w : Word n) :=
    lowResidual (some (isOne ((E.symm w).1 (Fin.last p)))) (some (isOne ((E.symm w).2 0)))
      (jumps w) (hammingDist w (glue y)) (2*d-3) d
  have h : (n-d).choose (d-2) ≤ ∑ w : Word n, f w :=
    large_low_budget (m:=p+1+q) (glue y) (fun w => some (isOne ((E.symm w).1 (Fin.last p))))
      (fun w => some (isOne ((E.symm w).2 0))) hd hJ
  rw [← E.sum_comp] at h
  have hi : (n-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
    apply h.trans
    unfold interiorResidual
    apply sum_le_sum
    intro x _
    dsimp only [f]
    rw [E.symm_apply_apply]
    exact Nat.le_add_right _ _
  exact interior_comparison_of_residual y (by omega) hn hi


private theorem terminal_third_large_comparison {m d : ℕ} (y : Word (m+1))
    (hd : 4 ≤ d) (hm : d ≤ m+1) (hJ : largeShell (m+1) d (jumps y)) :
    outsideBall (m+2) (2*d-3) d (oneEndpoint y) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) y +
      outsideBall (m+3) (2*d-3) d (fun _=>0) ≤
    outsideBall (m+3) (2*d-3) d (twoEndpoint y) +
      outsideBall (m+2) (2*d-3) d (fun _=>0) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have h := large_low_budget y (fun x => some (isOne (x (Fin.last m)))) (fun _ => none) hd hJ
  have he := endpoint_deletion_exact (k:=2*d-3) (d:=d) y (by omega) (by omega)
  have hbase := constant_endpoint_binomial m d (by omega) hm
  rw [show 2*d-3-2=2*(d-1)-3 by omega] at he
  omega

end RunCounts.Deletion
end

section
open Finset OMA.S_mo_491521 RunCounts RunCounts.Deletion

private theorem outside_complement {n k d : ℕ} (y : Fin n → Fin 2) :
    outsideBall n k d (fun i => y i + 1) = outsideBall n k d y := by
  let E : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    ⟨fun x i => x i + 1, fun x i => x i - 1,
      fun x => by funext i; simp, fun x => by funext i; simp⟩
  have same (a b c : Fin 2) : (a+c ≠ b+c) ↔ a ≠ b :=
    ⟨fun h e => h (congrArg (· + c) e), fun h e => h (add_right_cancel e)⟩
  have hj (x : Fin n → Fin 2) : jumps (E x) = jumps x := by
    unfold jumps
    simp only [E, Equiv.coe_fn_mk, same]
  have hd (x : Fin n → Fin 2) : hammingDist (E x) (E y) = hammingDist x y :=
    hammingDist_comp (x:=x) (y:=y) (fun _ b => b+1) (fun _ _ _ h => add_right_cancel h)
  symm
  unfold outsideBall
  apply card_equiv E
  intro x
  simp only [mem_filter, mem_univ, true_and]
  change (hammingDist x y ≤ d ∧ k < jumps x) ↔
    (hammingDist (E x) (E y) ≤ d ∧ k < jumps (E x))
  rw [hd, hj]

private theorem endpoint_compare_r5 {m d : ℕ} (y : Fin (m+3) → Fin 2)
    (hd : 3 ≤ d) (hn : 2*d+2 < m+3)
    (hRadius : ∀ (m : ℕ) (y : Fin (m+1) → Fin 2), 6 ≤ m+1 →
    m+1-3 ≤
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y≤1 ∧ 3≤jumps x)).card +
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y=2 ∧ jumps x=3 ∧ x (Fin.last m)=1)).card)
    (hpair : y ⟨m+1, by omega⟩ = y ⟨m+2, by omega⟩)
    (hjump : 4*d-8 ≤ jumps (fun i : Fin (m+1) => y ⟨i.val, by have := i.isLt; omega⟩) ∨
      (4 ≤ d ∧ 4*d-9 ≤ jumps (fun i : Fin (m+1) => y ⟨i.val, by have := i.isLt; omega⟩)) ∨
      (∃ c : Fin 2, ∀ a : Fin (m+1), y ⟨a.val,by have := a.isLt; omega⟩=c) ∨
      (d=3)) :
    outsideBall (m+2) (2*d-3) d (fun i => y ⟨i.val, by have := i.isLt; omega⟩) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun i => y ⟨i.val, by have := i.isLt; omega⟩) +
      outsideBall (m+3) (2*d-3) d (fun _ => 1) ≤
      outsideBall (m+3) (2*d-3) d y +
      outsideBall (m+2) (2*d-3) d (fun _ => 1) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _ => 1) := by
  let v : Fin (m+1) → Fin 2 := fun i => y ⟨i.val, by have := i.isLt; omega⟩
  let b := y ⟨m+1, by omega⟩
  let x : Fin (m+1) → Fin 2 := fun i => v i + b
  have twice (a : Fin 2) : a+a = 0 := by fin_cases a <;> decide
  have hb := twice b
  have hshift (n k r : ℕ) (w : Fin n → Fin 2) :
      outsideBall n k r (fun i => w i + b) = outsideBall n k r w := by
    have splitBit (a : Fin 2) : a=0 ∨ a=1 := by fin_cases a <;> decide
    rcases splitBit b with h|h
    · simp [h]
    · simpa only [h] using outside_complement (k:=k) (d:=r) w
  have same (a c : Fin 2) : (a+b ≠ c+b) ↔ a ≠ c :=
    ⟨fun h e => h (congrArg (· + b) e), fun h e => h (add_right_cancel e)⟩
  have hj : jumps x = jumps v := by unfold jumps; simp only [x, same]
  have hf (n k r : ℕ) : outsideBall n k r (fun _ => 0) =
      outsideBall n k r (fun _ => 1) := by
    simpa using (outside_complement (k:=k) (d:=r) (fun _ : Fin n => 0)).symm
  have h1 : oneEndpoint x = fun i => y ⟨i.val, by have := i.isLt; omega⟩ + b := by
    funext i
    refine Fin.addCases (m:=m+1) (n:=1) (fun j => ?_) (fun j => ?_) i
    · rw [oneEndpoint, Fin.append_left]
      rfl
    · rw [oneEndpoint, Fin.append_right, Fin.eq_zero j]
      change (0 : Fin 2) = b+b
      exact hb.symm
  have h2 : twoEndpoint x = fun i => y i + b := by
    funext i
    refine Fin.addCases (m:=m+1) (n:=2) (fun j => ?_) (fun j => ?_) i
    · rw [twoEndpoint, Fin.append_left]
      rfl
    · rw [twoEndpoint, Fin.append_right]
      fin_cases j
      · change (0 : Fin 2) = b+b
        exact hb.symm
      · have hp : y ((1 : Fin 2).natAdd (m+1)) = b := hpair.symm
        change (0 : Fin 2) = y ((1 : Fin 2).natAdd (m+1))+b
        rw [hp]
        exact hb.symm
  have hcomp : outsideBall (m+2) (2*d-3) d (oneEndpoint x) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) x +
      outsideBall (m+3) (2*d-3) d (fun _=>0) ≤
      outsideBall (m+3) (2*d-3) d (twoEndpoint x) +
      outsideBall (m+2) (2*d-3) d (fun _=>0) +
      outsideBall (m+1) (2*(d-1)-3) (d-1) (fun _=>0) := by
    rcases hjump with h | ⟨hD,hJ⟩ | ⟨c,hc⟩ | hD
    · exact endpoint_pair_high_comparison x hd (by omega)
        (Or.inr ⟨by by_cases hD : 4 ≤ d; exact Or.inl hD; exact Or.inr (by omega), by rw [hj]; exact h⟩)
    · exact terminal_lower_comparison x hD (by omega) (by rw [hj]; exact hJ)
    · have he : x = fun _=>c+b := by
        funext a
        change y ⟨a.val,by have := a.isLt; omega⟩+b=c+b
        rw [hc a]
      rw [he]
      exact (constant_shortened_terminal_comparison m d (c+b) hd).le
    · subst d
      exact terminal_radius_three_all x (by omega) (hRadius m x (by omega))
  simpa only [h1,h2,hshift,hf,x] using hcomp

private theorem endpoint_compare_r5_high {m k d : ℕ} (y : Fin (m+3) → Fin 2)
    (hk : 2 ≤ k) (hd : 2 ≤ d) (hn : 2*d+1 < m+3)
    (hpair : y ⟨m+1, by omega⟩ = y ⟨m+2, by omega⟩)
    (hjump : let v : Fin (m+1) → Fin 2 := fun i => y ⟨i.val, by have := i.isLt; omega⟩
      k+2*(d-2) ≤ jumps v) :
    outsideBall (m+2) k d (fun i => y ⟨i.val, by have := i.isLt; omega⟩) +
      outsideBall (m+1) (k-2) (d-1) (fun i => y ⟨i.val, by have := i.isLt; omega⟩) +
      outsideBall (m+3) k d (fun _ => 1) ≤
      outsideBall (m+3) k d y +
      outsideBall (m+2) k d (fun _ => 1) +
      outsideBall (m+1) (k-2) (d-1) (fun _ => 1) := by
  let v : Fin (m+1) → Fin 2 := fun i => y ⟨i.val, by have := i.isLt; omega⟩
  let b := y ⟨m+1, by omega⟩
  let x : Fin (m+1) → Fin 2 := fun i => v i + b
  have twice (a : Fin 2) : a+a = 0 := by fin_cases a <;> decide
  have hb := twice b
  have hshift (n k r : ℕ) (w : Fin n → Fin 2) :
      outsideBall n k r (fun i => w i + b) = outsideBall n k r w := by
    have splitBit (a : Fin 2) : a=0 ∨ a=1 := by fin_cases a <;> decide
    rcases splitBit b with h|h
    · simp [h]
    · simpa only [h] using outside_complement (k:=k) (d:=r) w
  have same (a c : Fin 2) : (a+b ≠ c+b) ↔ a ≠ c :=
    ⟨fun h e => h (congrArg (· + b) e), fun h e => h (add_right_cancel e)⟩
  have hj : jumps x = jumps v := by unfold jumps; simp only [x, same]
  have hf (n k r : ℕ) : outsideBall n k r (fun _ => 0) =
      outsideBall n k r (fun _ => 1) := by
    simpa using (outside_complement (k:=k) (d:=r) (fun _ : Fin n => 0)).symm
  have h1 : oneEndpoint x = fun i => y ⟨i.val, by have := i.isLt; omega⟩ + b := by
    funext i
    refine Fin.addCases (m:=m+1) (n:=1) (fun j => ?_) (fun j => ?_) i
    · rw [oneEndpoint, Fin.append_left]
      rfl
    · rw [oneEndpoint, Fin.append_right, Fin.eq_zero j]
      change (0 : Fin 2) = b+b
      exact hb.symm
  have h2 : twoEndpoint x = fun i => y i + b := by
    funext i
    refine Fin.addCases (m:=m+1) (n:=2) (fun j => ?_) (fun j => ?_) i
    · rw [twoEndpoint, Fin.append_left]
      rfl
    · rw [twoEndpoint, Fin.append_right]
      fin_cases j
      · change (0 : Fin 2) = b+b
        exact hb.symm
      · have hp : y ((1 : Fin 2).natAdd (m+1)) = b := hpair.symm
        change (0 : Fin 2) = y ((1 : Fin 2).natAdd (m+1))+b
        rw [hp]
        exact hb.symm
  have hcomp : outsideBall (m+2) k d (oneEndpoint x) +
      outsideBall (m+1) (k-2) (d-1) x +
      outsideBall (m+3) k d (fun _=>0) ≤
      outsideBall (m+3) k d (twoEndpoint x) +
      outsideBall (m+2) k d (fun _=>0) +
      outsideBall (m+1) (k-2) (d-1) (fun _=>0) := by
    obtain ⟨m',rfl⟩ : ∃ m', m=m'+1 := ⟨m-1,by omega⟩
    obtain ⟨r,rfl⟩ : ∃ r, d=r+2 := ⟨d-2,by omega⟩
    have hJ : k+2*r ≤ jumps x := by rw [hj]; change k+2*(r+2-2) ≤ jumps v at hjump; omega
    simpa only [show r+2-1=r+1 by omega] using endpoint_general_protected_comparison x hk hJ
  simpa only [h1,h2,hshift,hf,x] using hcomp
end

section
open Finset OMA.S_mo_491521 R5PathEdges RunCounts RunCounts.Deletion

private theorem outside_reverse {n k d : ℕ} (y : Fin n → Fin 2) :
    outsideBall n k d (fun i => y i.rev) = outsideBall n k d y := by
  let E : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    ⟨fun x i => x i.rev, fun x i => x i.rev,
      fun x => by funext i; simp, fun x => by funext i; simp⟩
  have hJ (x : Fin n → Fin 2) : jumps (E x) = jumps x := by
    cases n with
    | zero =>
        congr 1
        exact Subsingleton.elim _ _
    | succ m =>
        rw [adjacent_sum, adjacent_sum]
        apply Fintype.sum_equiv Fin.revPerm
        intro i
        simp only [E,Equiv.coe_fn_mk,Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply]
        exact if_congr ne_comm rfl rfl
  have hD (x : Fin n → Fin 2) : hammingDist (E x) (E y) = hammingDist x y := by
    unfold hammingDist
    apply card_equiv Fin.revPerm
    intro i
    simp [E]
  symm
  unfold outsideBall
  apply card_equiv E
  intro x
  simp only [mem_filter, mem_univ, true_and]
  change (_ ∧ _) ↔ (hammingDist (E x) (E y) ≤ d ∧ k < jumps (E x))
  rw [hD, hJ]

private theorem reverse_append_prefix {a b : ℕ} (y : Fin (a+b) → Fin 2) :
    (fun i : Fin a => y ((i.castAdd b).rev)) =
      fun i : Fin a => (fun j : Fin a => y ⟨b+j.val,by have := j.isLt; omega⟩) i.rev := by
  funext i
  congr 1
  apply Fin.ext
  have hi := i.isLt
  simp [Fin.val_rev]
  omega

private theorem transfer_left_delete {m k k' d : ℕ} (y : Fin (m+3) → Fin 2)
    (h : outsideBall (m+2) k d (fun a => y ((a.castAdd 1).rev)) +
          outsideBall (m+1) k' (d-1) (fun a => y ((a.castAdd 2).rev)) +
          outsideBall (m+3) k d (fun _ => 1) ≤
        outsideBall (m+3) k d (fun i => y i.rev) +
          outsideBall (m+2) k d (fun _ => 1) +
          outsideBall (m+1) k' (d-1) (fun _ => 1)) :
    outsideBall (m+2) k d (fun a => y ⟨1+a.val,by have := a.isLt; omega⟩) +
      outsideBall (m+1) k' (d-1) (fun a => y ⟨2+a.val,by have := a.isLt; omega⟩) +
      outsideBall (m+3) k d (fun _ => 1) ≤
    outsideBall (m+3) k d y + outsideBall (m+2) k d (fun _ => 1) +
      outsideBall (m+1) k' (d-1) (fun _ => 1) := by
  rw [reverse_append_prefix (a:=m+2) (b:=1),
      reverse_append_prefix (a:=m+1) (b:=2)] at h
  simpa only [outside_reverse (k:=k) (d:=d) y,
    outside_reverse (k:=k) (d:=d) (fun a : Fin (m+2) => y ⟨1+a.val,by have := a.isLt; omega⟩),
    outside_reverse (k:=k') (d:=d-1) (fun a : Fin (m+1) => y ⟨2+a.val,by have := a.isLt; omega⟩)] using h
end

section
open Finset OMA.S_mo_491521 RunCounts RunCounts.Deletion

namespace InteriorTransfer

private theorem add_same_ne (a b c : Fin 2) : (a+c ≠ b+c) ↔ a ≠ b :=
  ⟨fun h e => h (congrArg (· + c) e), fun h e => h (add_right_cancel e)⟩

private theorem shift_outside {n k d : ℕ} (y : Fin n → Fin 2) (b : Fin 2) :
    outsideBall n k d (fun i => y i+b) = outsideBall n k d y := by
  let E : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    ⟨fun x i => x i+b, fun x i => x i-b,
      fun x => by funext i; simp, fun x => by funext i; simp⟩
  have hj (x : Fin n → Fin 2) : jumps (E x) = jumps x := by
    unfold jumps
    simp only [E, Equiv.coe_fn_mk, add_same_ne]
  have hd (x : Fin n → Fin 2) : hammingDist (E x) (E y) = hammingDist x y :=
    hammingDist_comp (x:=x) (y:=y) (fun _ a => a+b) (fun _ _ _ h => add_right_cancel h)
  symm
  unfold outsideBall
  apply card_equiv E
  intro x
  simp only [mem_filter, mem_univ, true_and]
  change (_ ∧ _) ↔ (hammingDist (E x) (E y) ≤ d ∧ k < jumps (E x))
  rw [hd, hj]

private def cutWord {n m : ℕ} (y : Fin n → Fin 2) (a t : ℕ) (hn : m+t=n) :
    Fin m → Fin 2 :=
  fun i => y ⟨i.val+(if i.val < a then 0 else t),by
    have := i.isLt
    split <;> omega⟩

private def thresholdWord (n s : ℕ) (a b : Fin 2) : Word n :=
  fun i => if i.val < s then a else b

private theorem word_ext_along_edges {m : ℕ} (y z : Word (m+1)) (h₀ : y 0=z 0)
    (hs : ∀ i : Fin m, y i.castSucc≠y i.succ ↔ z i.castSucc≠z i.succ) : y=z := by
  have other (b c : Fin 2) (h : b≠c) : c=b+1 := by
    fin_cases b <;> fin_cases c <;> simp_all
  have all (j : ℕ) (hj : j < m+1) : y ⟨j,hj⟩=z ⟨j,hj⟩ := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
        let i : Fin m := ⟨j,by omega⟩
        have hp : y i.castSucc=z i.castSucc := ih (by omega)
        change y i.succ=z i.succ
        by_cases hy : y i.castSucc=y i.succ
        · have hz : z i.castSucc=z i.succ := by
            by_contra h
            exact ((hs i).2 h) hy
          exact hy.symm.trans (hp.trans hz)
        · rw [other _ _ hy,other _ _ ((hs i).1 hy),hp]
  funext i
  exact all i.val i.isLt

private theorem threshold_of_low_jumps {m : ℕ} (y : Word (m+1)) (hj : jumps y≤1) :
    ∃ s : ℕ, ∃ a b : Fin 2, y=thresholdWord (m+1) s a b := by
  by_cases h : (changeEdges y).Nonempty
  · obtain ⟨i,hi⟩ := h
    have hcard : (changeEdges y).card≤1 := by rwa [changeEdges_card]
    refine ⟨i.val+1,y 0,y 0+1,?_⟩
    apply word_ext_along_edges
    · simp [thresholdWord]
    · intro j
      have hy : y j.castSucc≠y j.succ ↔ j=i := by
        constructor
        · intro he
          exact card_le_one.mp hcard j (mem_filter.mpr ⟨mem_univ _,he⟩) i hi
        · rintro rfl
          exact (mem_filter.mp hi).2
      rw [hy]
      have hn : y 0≠y 0+1 := by generalize y 0 = b; fin_cases b <;> decide
      simp only [thresholdWord,Fin.val_castSucc,Fin.val_succ]
      split_ifs with hl hr hr
      · refine iff_of_false (fun e => ?_) (fun e => e rfl)
        have hval := congrArg Fin.val e
        omega
      · refine ⟨fun _ => hn,fun _ => Fin.ext (by omega)⟩
      · omega
      · refine iff_of_false (fun e => ?_) (fun e => e rfl)
        have hval := congrArg Fin.val e
        omega
  · refine ⟨0,y 0,y 0,?_⟩
    apply word_ext_along_edges
    · simp [thresholdWord]
    · intro j
      have he : y j.castSucc=y j.succ := by
        by_contra hn
        exact h ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
      simp [thresholdWord,he]

private theorem outsideBall_constant {n k d : ℕ} (a : Fin 2) :
    outsideBall n k d (fun _=>a)=outsideBall n k d (fun _=>1) := by
  fin_cases a
  · symm
    simpa using outside_complement (k:=k) (d:=d) (fun _ : Fin n => (0 : Fin 2))
  · rfl

private theorem outsideBall_threshold_odd {n s k d : ℕ} (a b : Fin 2) (hk : k%2=1) :
    outsideBall n k d (thresholdWord n s a b)=outsideBall n k d (fun _=>1) := by
  by_cases hs : s=0
  · subst s
    have h : thresholdWord n 0 a b=fun _=>b := by
      funext i
      exact if_neg (by omega)
    rw [h]
    exact outsideBall_constant b
  by_cases he : n ≤ s
  · have h : thresholdWord n s a b=fun _=>a := by
      funext i
      exact if_pos (i.isLt.trans_le he)
    rw [h]
    exact outsideBall_constant a
  by_cases hab : a=b
  · subst b
    have h : thresholdWord n s a a = fun _=>a := by
      funext i
      unfold thresholdWord
      split <;> rfl
    rw [h]
    exact outsideBall_constant a
  obtain ⟨p,rfl⟩ : ∃ p,s=p+1 := ⟨s-1,by omega⟩
  obtain ⟨q,hn⟩ : ∃ q,n=(p+1)+(q+1) := ⟨n-(p+1)-1,by omega⟩
  subst n
  have hp : thresholdWord (p+1+(q+1)) (p+1) a b =
      Fin.append (fun _ : Fin (p+1)=>a) (fun _ : Fin (q+1)=>b) := by
    funext i
    induction i using Fin.addCases with
    | left j => simp [thresholdWord,j.isLt]
    | right j =>
        rw [Fin.append_right]
        exact if_neg (by simp only [Fin.val_natAdd]; omega)
  rw [hp,outsideBall_two_blocks_odd hk a b hab]
  exact outsideBall_constant (n:=p+1+(q+1)) (k:=k) (d:=d) 0

private theorem cut_threshold {n m t i s : ℕ} (a b : Fin 2) (h : m+t=n) :
    cutWord (thresholdWord n s a b) i t h =
      thresholdWord m (if s ≤ i then s else max i (s-t)) a b := by
  funext j
  change (if j.val+(if j.val < i then 0 else t) < s then a else b) =
    (if j.val < (if s ≤ i then s else max i (s-t)) then a else b)
  apply if_congr _ rfl rfl
  by_cases hji : j.val < i <;> by_cases hsi : s ≤ i <;>
    simp only [hji,hsi,if_true,if_false,Nat.add_zero] <;> omega

private theorem r5_h1_low_jumps {n d : ℕ} (hd : 3≤d) (hn : 2*d+2 < n)
    (y : Word n) (hj : jumps y≤1)
    (hf : ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j) :
    ∃ (u : Word (n-1)) (v : Word (n-2)),
       outsideBall (n-1) (2*d-3) d u + outsideBall (n-2) (2*(d-1)-3) (d-1) v +
          outsideBall n (2*d-3) d (fun _=>1) ≤
       outsideBall n (2*d-3) d y + outsideBall (n-1) (2*d-3) d (fun _=>1) +
          outsideBall (n-2) (2*(d-1)-3) (d-1) (fun _=>1) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨s,a,b,hy⟩ := threshold_of_low_jumps y hj
  obtain ⟨i,j,hij,he⟩ := hf
  have hi : i.val+1 < m+1 := by have := j.isLt; omega
  have hk : (2*d-3)%2=1 := by omega
  have hk' : (2*(d-1)-3)%2=1 := by omega
  refine ⟨cutWord y i.val 1 (by omega),cutWord y i.val 2 (by omega),?_⟩
  rw [hy,cut_threshold,cut_threshold,outsideBall_threshold_odd a b hk,
    outsideBall_threshold_odd a b hk',outsideBall_threshold_odd a b hk]
  omega

private theorem extend_pair {p q k k' d : ℕ}
    (y : Fin ((p+1)+2+(q+1)) → Fin 2)
    (hpair : y ⟨p+1,by omega⟩ = y ⟨p+2,by omega⟩)
    (hCompare : ∀ z : Sides p q,
      (∀ i : Fin ((p+1)+(q+1)), glue z i =
        cutWord y (p+1) 2 (by omega) i + y ⟨p+1,by omega⟩) →
      outsideBall ((p+1)+1+(q+1)) k d (insertOne z false) +
      outsideBall ((p+1)+(q+1)) k' (d-1) (glue z) +
      outsideBall ((p+1)+2+(q+1)) k d (fun _=>0) ≤
      outsideBall ((p+1)+2+(q+1)) k d (insertTwo z false false) +
      outsideBall ((p+1)+1+(q+1)) k d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) k' (d-1) (fun _=>0)) :
    outsideBall ((p+1)+1+(q+1)) k d (cutWord y (p+1) 1 (by omega)) +
    outsideBall ((p+1)+(q+1)) k' (d-1) (cutWord y (p+1) 2 (by omega)) +
    outsideBall ((p+1)+2+(q+1)) k d (fun _=>1) ≤
    outsideBall ((p+1)+2+(q+1)) k d y +
    outsideBall ((p+1)+1+(q+1)) k d (fun _=>1) +
    outsideBall ((p+1)+(q+1)) k' (d-1) (fun _=>1) := by
  let b := y ⟨p+1,by omega⟩
  have twice (a : Fin 2) : a+a=0 := by fin_cases a <;> decide
  let z : Sides p q := (fun i => y ⟨i.val,by have := i.isLt; omega⟩+b,
    fun i => y ⟨p+3+i.val,by have := i.isLt; omega⟩+b)
  have hzero (n k r : ℕ) : outsideBall n k r (fun _=>0) = outsideBall n k r (fun _=>1) := by
    simpa using (shift_outside (fun _ : Fin n => 0) (k:=k) (d:=r) 1).symm
  have hGlue : glue z = fun i => cutWord y (p+1) 2 (by omega) i+b := by
    funext i
    induction i using Fin.addCases with
    | left j =>
        rw [glue, Fin.append_left]
        simp [z,cutWord,j.isLt]
    | right j =>
        rw [glue, Fin.append_right]
        have hj : ¬ p+1+j.val < p+1 := by omega
        simp [z,cutWord,hj,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hOne : insertOne z false = fun i => cutWord y (p+1) 1 (by omega) i+b := by
    funext i
    induction i using Fin.addCases with
    | left j =>
        rw [insertOne, joinThree, Fin.append_left]
        induction j using Fin.addCases with
        | left a =>
            rw [Fin.append_left]
            simp [z,cutWord,a.isLt]
        | right a =>
            rw [Fin.append_right, Fin.eq_zero a]
            simp only [cutWord,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,Nat.add_zero,lt_self_iff_false,if_false]
            change (0 : Fin 2) = y ⟨p+2,by omega⟩+b
            rw [←hpair]
            exact (twice b).symm
    | right j =>
        rw [insertOne, joinThree, Fin.append_right]
        have hj : ¬ p+1+1+j.val < p+1 := by omega
        simp [z,cutWord,hj,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have hTwo : insertTwo z false false = fun i => y i+b := by
    funext i
    induction i using Fin.addCases with
    | left j =>
        rw [insertTwo, joinThree, Fin.append_left]
        induction j using Fin.addCases with
        | left a =>
            rw [Fin.append_left]
            rfl
        | right a =>
            rw [Fin.append_right]
            fin_cases a
            · change (0 : Fin 2) = b+b
              exact (twice b).symm
            · change (0 : Fin 2) = y ⟨p+2,by omega⟩+b
              rw [←hpair]
              exact (twice b).symm
    | right j =>
        rw [insertTwo, joinThree, Fin.append_right]
        rfl
  have h := hCompare z (congrFun hGlue)
  simpa only [hGlue,hOne,hTwo,shift_outside,hzero] using h

private theorem interior_release_diagonal {p q d : ℕ}
    (y : Fin ((p+1)+2+(q+1)) → Fin 2)
    (hd : 3 ≤ d) (hn : 2*d+2 < (p+1)+2+(q+1))
    (hpair : y ⟨p+1,by omega⟩ = y ⟨p+2,by omega⟩)
    (hJ : 4*d-8 ≤ jumps (cutWord y (p+1) 2 (by omega) : Fin ((p+1)+(q+1)) → Fin 2) ∨
      (4 ≤ d ∧ 4*d-10 ≤ jumps (cutWord y (p+1) 2 (by omega) : Fin ((p+1)+(q+1)) → Fin 2) ∧
        y ⟨p,by omega⟩ = y ⟨p+3,by omega⟩) ∨
      (d=3 ∧ y ⟨p,by omega⟩ = y ⟨p+3,by omega⟩ ∧
        let v : Fin ((p+1)+(q+1)) → Fin 2 := cutWord y (p+1) 2 (by omega)
        jumps v=3 ∨ (jumps v=2 ∧ ∀ i : Fin (p+1+q),
          v i.castSucc≠v i.succ → i.val=0 ∨ i.val+1=p+1+q))) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (cutWord y (p+1) 1 (by omega)) +
    outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (cutWord y (p+1) 2 (by omega)) +
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>1) ≤
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d y +
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>1) +
    outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>1) := by
  apply extend_pair y hpair
  intro z hz
  have eq : jumps (glue z) = jumps (cutWord y (p+1) 2 (by omega) : Fin ((p+1)+(q+1)) → Fin 2) := by
    unfold jumps
    simp only [hz,add_same_ne]
  rcases hJ with h | ⟨hD,h,hFlat⟩ | ⟨hD,hFlat,hJ⟩
  · apply interior_pair_high_comparison z hd (by omega)
    exact Or.inr ⟨by by_cases he : 4 ≤ d; exact Or.inl he; exact Or.inr (by omega),eq ▸ h⟩
  · have hl := hz ((Fin.last p).castAdd (q+1))
    rw [glue,Fin.append_left] at hl
    simp [cutWord] at hl
    have hr := hz ((0 : Fin (q+1)).natAdd (p+1))
    rw [glue,Fin.append_right] at hr
    simp [cutWord] at hr
    have he : z.1 (Fin.last p)=z.2 0 := by
      have hEq : y ⟨p,by omega⟩ = y ⟨p+1+2,by omega⟩ := hFlat
      rw [hl,hr,hEq]
    have hJ' : 4*d-10 ≤ jumps (glue z) := eq ▸ h
    by_cases hh : 4*d-9 ≤ jumps (glue z)
    · exact interior_equal_lower_comparison z hD (by omega) he hh
    · exact interior_equal_one_lower_comparison z hD (by omega) he (by omega)
  · subst d
    have hl := hz ((Fin.last p).castAdd (q+1))
    rw [glue,Fin.append_left] at hl
    simp [cutWord] at hl
    have hr := hz ((0 : Fin (q+1)).natAdd (p+1))
    rw [glue,Fin.append_right] at hr
    simp [cutWord] at hr
    have he : z.1 (Fin.last p)=z.2 0 := by
      have hEq : y ⟨p,by omega⟩ = y ⟨p+1+2,by omega⟩ := hFlat
      rw [hl,hr,hEq]
    have hg : glue z = fun i => cutWord y (p+1) 2 (by omega) i+y ⟨p+1,by omega⟩ := funext hz
    have hJ' : jumps (glue z)=3 ∨ (jumps (glue z)=2 ∧
        ∀ i : Fin (p+1+q), glue z i.castSucc≠glue z i.succ → i.val=0 ∨ i.val+1=p+1+q) := by
      rw [eq]
      rcases hJ with h | ⟨h,hs⟩
      · exact Or.inl h
      · refine Or.inr ⟨h,fun i hi => hs i ?_⟩
        exact (add_same_ne _ _ _).1 (by simpa only [hg] using hi)
    exact interior_three_comparison z (by omega) hJ' he


private theorem interior_release_high {p q k d : ℕ}
    (y : Fin ((p+1)+2+(q+1)) → Fin 2) (hk : 2 ≤ k) (hd : 2 ≤ d)
    (hpair : y ⟨p+1,by omega⟩ = y ⟨p+2,by omega⟩)
    (hJ : let v : Fin ((p+1)+(q+1)) → Fin 2 := cutWord y (p+1) 2 (by omega)
      k+2*(d-2) < jumps v ∨ (k+2*(d-2) ≤ jumps v+1 ∧
        y ⟨p,by omega⟩=y ⟨p+3,by omega⟩)) :
    outsideBall ((p+1)+1+(q+1)) k d (cutWord y (p+1) 1 (by omega)) +
    outsideBall ((p+1)+(q+1)) (k-2) (d-1) (cutWord y (p+1) 2 (by omega)) +
    outsideBall ((p+1)+2+(q+1)) k d (fun _=>1) ≤
    outsideBall ((p+1)+2+(q+1)) k d y +
    outsideBall ((p+1)+1+(q+1)) k d (fun _=>1) +
    outsideBall ((p+1)+(q+1)) (k-2) (d-1) (fun _=>1) := by
  apply extend_pair y hpair
  intro z hz
  have eq : jumps (glue z) = jumps (cutWord y (p+1) 2 (by omega) : Fin ((p+1)+(q+1)) → Fin 2) := by
    unfold jumps
    simp only [hz,add_same_ne]
  obtain ⟨r,rfl⟩ : ∃ r, d=r+2 := ⟨d-2,by omega⟩
  rcases hJ with h | ⟨h,hL⟩
  · have hlarge : k+2*r < jumps (glue z) := by rw [eq]; simpa using h
    simpa using all_interior_high_comparison z hk hlarge
  · have hl := hz ((Fin.last p).castAdd (q+1))
    rw [glue,Fin.append_left] at hl
    simp [cutWord] at hl
    have hr := hz ((0 : Fin (q+1)).natAdd (p+1))
    rw [glue,Fin.append_right] at hr
    simp [cutWord] at hr
    have he : z.1 (Fin.last p)=z.2 0 := by
      have hEq : y ⟨p,by omega⟩ = y ⟨p+1+2,by omega⟩ := hL
      rw [hl,hr,hEq]
    have hlarge : k+2*r ≤ jumps (glue z)+1 := by rw [eq]; simpa using h
    simpa using interior_general_protected_comparison z hk he hlarge

end InteriorTransfer
end

section

open Finset OMA.S_mo_491521 RunCounts RunCounts.Deletion

private theorem use_deleted_lengths {n k k' d a b : ℕ} (y : Fin n → Fin 2)
    (ha : a=n-1) (hb : b=n-2)
    (u : Fin a → Fin 2) (v : Fin b → Fin 2)
    (h : outsideBall a k d u + outsideBall b k' (d-1) v + outsideBall n k d (fun _=>1) ≤
      outsideBall n k d y + outsideBall a k d (fun _=>1) + outsideBall b k' (d-1) (fun _=>1)) :
    ∃ u : Fin (n-1) → Fin 2, ∃ v : Fin (n-2) → Fin 2,
      outsideBall (n-1) k d u + outsideBall (n-2) k' (d-1) v + outsideBall n k d (fun _=>1) ≤
      outsideBall n k d y + outsideBall (n-1) k d (fun _=>1) +
        outsideBall (n-2) k' (d-1) (fun _=>1) := by
  subst a
  subst b
  exact ⟨u,v,h⟩

end

end R5Endpoint

/-!
Delete an adjacent equal pair in a center. Compare the volume above the
cutoff with those after deleting one bit and after deleting both bits.
The first remaining diagonal and the smaller cutoffs have different
constant-center residuals. H3 records the boundary cases needed by the
length induction. The cutoff near twice the radius and the alternating
case follow the argument of @Ho2ru in the public problem brief.
-/
section
open Finset

namespace FlatPairSelection

private def hit {m : ℕ} (S : Finset (Fin m)) (a : ℕ) : Prop :=
  ∃ i ∈ S, (i : ℕ) = a

private theorem at_most_four {m : ℕ} {S : Finset (Fin m)}
    {a b c e f : ℕ} (hab : a < b) (hbc : b < c) (hce : c < e) (hef : e < f)
    (ha : hit S a) (hb : hit S b) (hc : hit S c) (he : hit S e) (hf : hit S f) :
    5 ≤ S.card := by
  classical
  obtain ⟨ia,hsa,hva⟩ := ha
  obtain ⟨ib,hsb,hvb⟩ := hb
  obtain ⟨ic,hsc,hvc⟩ := hc
  obtain ⟨ie,hse,hve⟩ := he
  obtain ⟨if',hsf,hvf⟩ := hf
  have hne (i j : Fin m) (h : i.val < j.val) : i ≠ j := by
    intro e
    rw [e] at h
    exact (lt_irrefl _ h)
  let T : Finset (Fin m) := {ia, ib, ic, ie, if'}
  have hsub : T ⊆ S := by
    intro i hi
    simp only [T, mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> assumption
  have hcard : T.card = 5 := by
    have hab' : ia ≠ ib := hne _ _ (by omega)
    have hac' : ia ≠ ic := hne _ _ (by omega)
    have hae' : ia ≠ ie := hne _ _ (by omega)
    have haf' : ia ≠ if' := hne _ _ (by omega)
    have hbc' : ib ≠ ic := hne _ _ (by omega)
    have hbe' : ib ≠ ie := hne _ _ (by omega)
    have hbf' : ib ≠ if' := hne _ _ (by omega)
    have hce' : ic ≠ ie := hne _ _ (by omega)
    have hcf' : ic ≠ if' := hne _ _ (by omega)
    have hef' : ie ≠ if' := hne _ _ (by omega)
    simp [T,card_insert_of_notMem,hab',hac',hae',haf',hbc',hbe',hbf',hce',hcf',hef']
  exact hcard ▸ card_le_card hsub

private theorem at_most_three {m : ℕ} {S : Finset (Fin m)} {a b c e : ℕ}
    (hab : a < b) (hbc : b < c) (hce : c < e)
    (ha : hit S a) (hb : hit S b) (hc : hit S c) (he : hit S e) :
    4 ≤ S.card := by
  classical
  obtain ⟨ia,hsa,hva⟩ := ha
  obtain ⟨ib,hsb,hvb⟩ := hb
  obtain ⟨ic,hsc,hvc⟩ := hc
  obtain ⟨ie,hse,hve⟩ := he
  have hne (i j : Fin m) (h : i.val < j.val) : i ≠ j := by
    intro e
    rw [e] at h
    exact (lt_irrefl _ h)
  let T : Finset (Fin m) := {ia, ib, ic, ie}
  have hsub : T ⊆ S := by
    intro i hi
    simp only [T,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have hcard : T.card = 4 := by
    have hab' : ia ≠ ib := hne _ _ (by omega)
    have hac' : ia ≠ ic := hne _ _ (by omega)
    have hae' : ia ≠ ie := hne _ _ (by omega)
    have hbc' : ib ≠ ic := hne _ _ (by omega)
    have hbe' : ib ≠ ie := hne _ _ (by omega)
    have hce' : ic ≠ ie := hne _ _ (by omega)
    simp [T,card_insert_of_notMem,hab',hac',hae',hbc',hbe',hce']
  exact hcard ▸ card_le_card hsub

private theorem two_window {m : ℕ} (S : Finset (Fin m)) (hm : 8 ≤ m)
    (hL : hit S 0) (hR : hit S (m-1)) (hJ : S.card ≤ 4) :
    ∃ a, 1 ≤ a ∧ a+2 < m ∧ ¬ hit S a ∧ ¬ hit S (a+1) := by
  by_contra! h
  have hw (a : ℕ) (ha : 1 ≤ a) (hb : a+2 < m) :
      ∃ i, a ≤ i ∧ i ≤ a+1 ∧ hit S i := by
    by_cases ha' : hit S a
    · exact ⟨a,by omega,by omega,ha'⟩
    · exact ⟨a+1,by omega,by omega,h a ha hb ha'⟩
  obtain ⟨a,ha,ha',hA⟩ := hw 1 (by omega) (by omega)
  obtain ⟨b,hb,hb',hB⟩ := hw 3 (by omega) (by omega)
  obtain ⟨c,hc,hc',hC⟩ := hw 5 (by omega) (by omega)
  have H := at_most_four (by omega) (by omega) (by omega) (by omega) hL hA hB hC hR
  omega

private theorem three_window {m : ℕ} (S : Finset (Fin m)) (hm : 8 ≤ m)
    (hL : hit S 0) (hR : hit S (m-1)) (hJ : S.card ≤ 3) :
    ∃ a, 1 ≤ a ∧ a+3 < m ∧ ¬ hit S a ∧ ¬ hit S (a+1) ∧ ¬ hit S (a+2) := by
  by_contra! h
  have hw (a : ℕ) (ha : 1 ≤ a) (hb : a+3 < m) :
      ∃ i, a ≤ i ∧ i ≤ a+2 ∧ hit S i := by
    by_cases ha' : hit S a
    · exact ⟨a,by omega,by omega,ha'⟩
    · by_cases hb' : hit S (a+1)
      · exact ⟨a+1,by omega,by omega,hb'⟩
      · exact ⟨a+2,by omega,by omega,h a ha hb ha' hb'⟩
  obtain ⟨a,ha,ha',hA⟩ := hw 1 (by omega) (by omega)
  obtain ⟨b,hb,hb',hB⟩ := hw 4 (by omega) (by omega)
  have H := at_most_three (by omega) (by omega) (by omega) hL hA hB hR
  omega

end FlatPairSelection

namespace FlatPairSelection

open OMA.S_mo_491521

private def trim {p q : ℕ} (y : Fin ((p+1)+2+(q+1)) → Fin 2) :
    Fin ((p+1)+(q+1)) → Fin 2 :=
  fun i => y ⟨i.val+(if i.val < p+1 then 0 else 2),by
    have := i.isLt
    split <;> omega⟩

private theorem trim_count {p q : ℕ} (y : Fin ((p+1)+2+(q+1)) → Fin 2)
    (hf : y ⟨p+1,by omega⟩ = y ⟨p+2,by omega⟩) :
    jumps y = jumps (trim y) +
      (if y ⟨p,by omega⟩ ≠ y ⟨p+1,by omega⟩ ∧ y ⟨p,by omega⟩ = y ⟨p+3,by omega⟩ then 2 else 0) := by
  let l (i : Fin (p+1)) := y ((i.castAdd 2).castAdd (q+1))
  let b (i : Fin 2) := y ((i.natAdd (p+1)).castAdd (q+1))
  let r (i : Fin (q+1)) := y (i.natAdd (p+1+2))
  have hy : Fin.append (Fin.append l b) r = y := by
    change Fin.append (Fin.append (fun i : Fin (p+1) => y ((i.castAdd 2).castAdd (q+1)))
      (fun i : Fin 2 => y ((i.natAdd (p+1)).castAdd (q+1)))) (fun i : Fin (q+1) => y (i.natAdd (p+1+2))) = y
    rw [Fin.append_castAdd_natAdd (f := fun i : Fin (p+1+2) => y (i.castAdd (q+1))),
      Fin.append_castAdd_natAdd (f := y)]
  have hv : Fin.append l r = trim y := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [trim,l,i.isLt] <;> rfl
    | right i =>
        have hn : ¬ p+1+i.val < p+1 := by omega
        rw [Fin.append_right]
        simp only [trim,Fin.val_natAdd,hn,if_false,r]
        apply congrArg y
        apply Fin.ext
        simp
        omega
  have hl : l (Fin.last p) = y ⟨p,by omega⟩ := rfl
  have hb₀ : b 0 = y ⟨p+1,by omega⟩ := rfl
  have hb₁ : b (Fin.last 1) = y ⟨p+2,by omega⟩ := rfl
  have hr : r 0 = y ⟨p+3,by omega⟩ := rfl
  have hlast : Fin.append l b (Fin.last (p+1+1)) = b (Fin.last 1) := by
    have e : Fin.last (p+1+1) = (Fin.last 1).natAdd (p+1) := Fin.ext rfl
    rw [e,Fin.append_right]
  have hzero : jumps b = 0 := by
    rw [R5Endpoint.R5PathEdges.adjacent_sum]
    simp only [Fin.sum_univ_one]
    have e : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have f : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [e,f,hb₀,hb₁,hf]
    simp
  rw [← hv]
  conv_lhs => rw [←hy]
  rw [R5Endpoint.RunCounts.jumps_append (p:=p+1+1),R5Endpoint.RunCounts.jumps_append l b,
      R5Endpoint.RunCounts.jumps_append l r,hlast,hzero,hb₀,hb₁,hl,hr,←hf]
  generalize y ⟨p,by omega⟩ = A
  generalize y ⟨p+1,by omega⟩ = B
  generalize y ⟨p+3,by omega⟩ = C
  fin_cases A <;> fin_cases B <;> fin_cases C <;> simp <;> omega

end FlatPairSelection

namespace FlatPairSelection

open OMA.S_mo_491521

private theorem find_site {m : ℕ} (S : Finset (Fin m)) (hm : 8 ≤ m)
    (hL : hit S 0) (hR : hit S (m-1))
    (hf : ∃ i : Fin m, i ∉ S) :
    ∃ a, 1 ≤ a ∧ a+2 ≤ m ∧ ¬ hit S a ∧
      (5 ≤ S.card ∨
        (4 ≤ S.card ∧ ¬ hit S (a-1)) ∨
        (2 ≤ a ∧ a+2 < m ∧ ¬ hit S (a-1) ∧ ¬ hit S (a+1))) := by
  by_cases h5 : 5 ≤ S.card
  · obtain ⟨i,hi⟩ := hf
    have hni : ¬ hit S i.val := by
      rintro ⟨j,hj,e⟩
      exact hi ((Fin.ext e : j=i) ▸ hj)
    have h0 : i.val ≠ 0 := fun e => hni (e ▸ hL)
    have h1 : i.val ≠ m-1 := fun e => hni (e ▸ hR)
    exact ⟨i.val,by omega,by have := i.isLt; omega,hni,Or.inl h5⟩
  by_cases h4 : 4 ≤ S.card
  · obtain ⟨a,ha,hm',hA,hB⟩ := two_window S hm hL hR (by omega)
    exact ⟨a+1,by omega,by omega,hB,Or.inr (Or.inl ⟨h4,by simpa using hA⟩)⟩
  · obtain ⟨a,ha,hm',hA,hB,hC⟩ := three_window S hm hL hR (by omega)
    exact ⟨a+1,by omega,by omega,hB,Or.inr (Or.inr
      ⟨by omega,by omega,by simpa using hA,hC⟩)⟩

private theorem end_only_of_two {m : ℕ} (v : Fin (m+1) → Fin 2) (hm : 2 ≤ m)
    (hL : v ⟨0,by omega⟩ ≠ v ⟨1,by omega⟩)
    (hR : v ⟨m-1,by omega⟩ ≠ v ⟨m,by omega⟩) :
    2 ≤ jumps v ∧ (jumps v=2 → ∀ i : Fin m,
      v i.castSucc≠v i.succ → i.val=0 ∨ i.val+1=m) := by
  let L : Fin m := ⟨0,by omega⟩
  let R : Fin m := ⟨m-1,by omega⟩
  let A : Finset (Fin m) := {L,R}
  let S : Finset (Fin m) := univ.filter (fun i : Fin m => v i.castSucc≠v i.succ)
  have hj : jumps v = S.card := by
    rw [R5Endpoint.R5PathEdges.adjacent_sum]
    simp only [S,card_filter]
  have hLR : L ≠ R := by
    intro e
    have E := congrArg Fin.val e
    simp only [L,R] at E
    omega
  have hcard : A.card=2 := by simp [A,card_insert_of_notMem,hLR]
  have hsub : A ⊆ S := by
    intro i hi
    simp only [A,mem_insert,mem_singleton] at hi
    simp only [S,mem_filter,mem_univ,true_and]
    rcases hi with rfl|rfl
    · exact hL
    · have e : R.succ = (⟨m,by omega⟩ : Fin (m+1)) := Fin.ext (by simp [R]; omega)
      rw [e]
      exact hR
  refine ⟨by simpa [hj,hcard] using card_le_card hsub,?_⟩
  intro h2 i hi
  have e : A = S := eq_of_subset_of_card_le hsub (by omega)
  have H : i ∈ A := e ▸ mem_filter.mpr ⟨mem_univ _,hi⟩
  simp only [A,mem_insert,mem_singleton] at H
  rcases H with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp [R]; omega)

end FlatPairSelection

namespace FlatPairSelection

open OMA.S_mo_491521

private theorem choose {m : ℕ} (y : Fin (m+1) → Fin 2) (hm : 8 ≤ m)
    (hL : y ⟨0,by omega⟩ ≠ y ⟨1,by omega⟩)
    (hR : y ⟨m-1,by omega⟩ ≠ y ⟨m,by omega⟩)
    (hf : ∃ i j : Fin (m+1), j.val=i.val+1 ∧ y i=y j) :
    ∃ p q : ℕ, ∃ h : m+1=(p+1)+2+(q+1),
      let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast h.symm i)
      let v := trim z
      z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ ∧
      (4 ≤ jumps v ∨ (z ⟨p,by omega⟩=z ⟨p+3,by omega⟩ ∧
        (jumps v=3 ∨ (jumps v=2 ∧ ∀ i : Fin (p+1+q),
          v i.castSucc≠v i.succ → i.val=0 ∨ i.val+1=p+1+q)))) := by
  let S : Finset (Fin m) := univ.filter (fun i : Fin m => y i.castSucc≠y i.succ)
  have hS : jumps y = S.card := by
    rw [R5Endpoint.R5PathEdges.adjacent_sum]
    simp only [S,card_filter]
  have hE (i : ℕ) (hi : i < m) :
      hit S i ↔ y ⟨i,by omega⟩ ≠ y ⟨i+1,by omega⟩ := by
    unfold hit
    simp only [S,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,e⟩
      obtain rfl : j = (⟨i,hi⟩ : Fin m) := Fin.ext e
      exact hj
    · exact fun hj => ⟨⟨i,hi⟩,hj,rfl⟩
  have hl := (hE 0 (by omega)).2 hL
  have hr := (hE (m-1) (by omega)).2 (by convert hR using 2 <;> apply Fin.ext <;> simp <;> omega)
  have hz : ∃ i : Fin m, i∉S := by
    obtain ⟨i,j,hv,he⟩ := hf
    have hi : i.val < m := by have := j.isLt; omega
    refine ⟨⟨i.val,hi⟩,?_⟩
    simpa [S,not_not,show (⟨i.val+1,by omega⟩ : Fin (m+1))=j from Fin.ext hv.symm] using he
  obtain ⟨a,ha,ha',haF,hsite⟩ := find_site S hm hl hr hz
  let p := a-1
  let q := m-(a+2)
  have ep : p+1=a := by dsimp [p]; omega
  have eq : a+q+2=m := by dsimp [q]; omega
  have e : m+1=(p+1)+2+(q+1) := by omega
  let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast e.symm i)
  let v := trim z
  have hZ : jumps z = jumps y := by
    have same {r t : ℕ} (h : r=t) (w : Fin r → Fin 2) :
        jumps (fun i : Fin t => w (Fin.cast h.symm i)) = jumps w := by subst t; rfl
    exact same e y
  have hflat (i : ℕ) (hi : i < m) (h : ¬ hit S i) :
      y ⟨i,by omega⟩ = y ⟨i+1,by omega⟩ := by
    simpa using mt (hE i hi).2 h
  have hpair : z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ := by
    simpa only [z,Fin.cast_mk,show p+2=a+1 by omega,ep] using hflat a (by omega) haF
  have hleft (h : ¬ hit S (a-1)) :
      z ⟨p,by omega⟩ = z ⟨p+1,by omega⟩ := by
    simpa only [z,Fin.cast_mk,p,show a-1+1=a by omega,ep] using hflat (a-1) (by omega) h
  have hright (h : ¬ hit S (a+1)) :
      z ⟨p+2,by omega⟩ = z ⟨p+3,by omega⟩ := by
    simpa only [z,Fin.cast_mk,show p+2=a+1 by omega,show p+3=a+1+1 by omega] using hflat (a+1) (by omega) h
  have hc := trim_count z hpair
  rw [hZ,hS] at hc
  change S.card = jumps v + _ at hc
  refine ⟨p,q,e,hpair,?_⟩
  change 4 ≤ jumps v ∨ (z ⟨p,by omega⟩=z ⟨p+3,by omega⟩ ∧
    (jumps v=3 ∨ (jumps v=2 ∧ ∀ i : Fin (p+1+q),
      v i.castSucc≠v i.succ → i.val=0 ∨ i.val+1=p+1+q)))
  rcases hsite with h | ⟨h,hguard⟩ | ⟨ha2,ha2',hgl,hgr⟩
  · split at hc
    · rename_i hloss
      by_cases hj : 4 ≤ jumps v
      · exact Or.inl hj
      · exact Or.inr ⟨hloss.2,Or.inl (by omega)⟩
    · exact Or.inl (by omega)
  · rw [hleft hguard] at hc
    simp only [ne_eq,not_true_eq_false,false_and,if_false,Nat.add_zero] at hc
    exact Or.inl (by omega)
  · have hgl' := hleft hgl
    have hgr' := hright hgr
    have hsame := hgl'.trans (hpair.trans hgr')
    rw [hgl'] at hc
    simp only [ne_eq,not_true_eq_false,false_and,if_false,Nat.add_zero] at hc
    have hLv : v ⟨0,by omega⟩ ≠ v ⟨1,by omega⟩ := by
      have h1 : 1 < p+1 := by omega
      simp only [v,trim,show 0<p+1 by omega,h1,if_true,Nat.add_zero,z,Fin.cast_mk] at *
      exact hL
    have hRv : v ⟨p+1+q-1,by omega⟩ ≠ v ⟨p+1+q,by omega⟩ := by
      have h1 : ¬ p+1+q-1 < p+1 := by omega
      have h2 : ¬ p+1+q < p+1 := by omega
      simpa only [v,trim,h1,h2,if_false,z,Fin.cast_mk,show p+1+q-1+2=m-1 by omega,
        show p+1+q+2=m by omega] using hR
    have hEnds := end_only_of_two (m:=p+1+q) v (by omega) hLv hRv
    by_cases h4 : 4 ≤ jumps v
    · exact Or.inl h4
    by_cases h3 : jumps v=3
    · exact Or.inr ⟨hsame,Or.inl h3⟩
    have h2 : jumps v=2 := by have := hEnds.1; omega
    exact Or.inr ⟨hsame,Or.inr ⟨h2,hEnds.2 h2⟩⟩

end FlatPairSelection

end

namespace FlatPairSelection

open OMA.S_mo_491521

private theorem terminal_trim_bound {m : ℕ} (y : Fin (m+3) → Fin 2)
    (hf : y ⟨m+1,by omega⟩ = y ⟨m+2,by omega⟩) :
    let j := jumps (fun i : Fin (m+1) => y (i.castAdd 2))
    jumps y ≤ j+1 ∧ j ≤ jumps y := by
  let l (i : Fin (m+1)) := y (i.castAdd 2)
  let b (i : Fin 2) := y (i.natAdd (m+1))
  have he : Fin.append l b=y := Fin.append_castAdd_natAdd (m:=m+1) (n:=2) (f:=y)
  have hb : jumps b=0 := by
    rw [R5Endpoint.R5PathEdges.adjacent_sum]
    simp only [Fin.sum_univ_one]
    change (if y ⟨m+1,by omega⟩ ≠ y ⟨m+2,by omega⟩ then 1 else 0)=0
    simp [hf]
  change jumps y ≤ jumps l+1 ∧ jumps l ≤ jumps y
  rw [←he, R5Endpoint.RunCounts.jumps_append l b,hb,Nat.add_zero]
  split <;> omega

private theorem reverse_jump_count {m : ℕ} (e : Fin (m+1) → Fin 2) :
    jumps (fun i => e i.rev) = jumps e := by
  rw [R5Endpoint.R5PathEdges.adjacent_sum,R5Endpoint.R5PathEdges.adjacent_sum]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp only [Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply]
  exact if_congr ne_comm rfl rfl

private theorem high_transition_domain {n d : ℕ} (hd : 4≤d) (hn : 2*d+2<n)
    (y : Fin n → Fin 2)
    (hEnd : ¬ (y ⟨n-2,by omega⟩ = y ⟨n-1,by omega⟩ ∧
      4*d-9 ≤ jumps (fun a : Fin (n-2) => y ⟨a.val,by have := a.isLt; omega⟩)))
    (hStart : ¬ (y (⟨n-2,by omega⟩ : Fin n).rev = y (⟨n-1,by omega⟩ : Fin n).rev ∧
      4*d-9 ≤ jumps (fun a : Fin (n-2) => y (⟨a.val,by have := a.isLt; omega⟩ : Fin n).rev)))
    (hInterior : ¬ ∃ p q : ℕ, ∃ e : n=(p+1)+2+(q+1),
      let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast e.symm i)
      let v := trim z
      z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ ∧
        (4*d-8 ≤ jumps v ∨ (4*d-10 ≤ jumps v ∧ z ⟨p,by omega⟩ = z ⟨p+3,by omega⟩)))
    (hf : ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j) :
    jumps y < 4*d-8 := by
  by_contra! hJ
  obtain ⟨i,j,hij,hpair⟩ := hf
  by_cases hright : i.val+2=n
  · have hi : i = (⟨n-2,by omega⟩ : Fin n) := Fin.ext (by simp; omega)
    have hj : j = (⟨n-1,by omega⟩ : Fin n) := Fin.ext (by simp; omega)
    have he : y ⟨n-2,by omega⟩ = y ⟨n-1,by omega⟩ := by
      simpa only [←hi,←hj] using hpair
    apply hEnd
    refine ⟨he,?_⟩
    obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
    have h := (terminal_trim_bound y (by
      convert he using 2 <;> apply Fin.ext <;> simp <;> omega)).1
    have hcast : (fun i : Fin (m+1) => y (i.castAdd 2)) =
        (fun a : Fin (m+3-2) => y ⟨a.val,by have := a.isLt; omega⟩) := rfl
    rw [hcast] at h
    omega
  by_cases hleft : i.val=0
  · obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
    let z : Fin (m+3) → Fin 2 := fun i => y i.rev
    have hRev : jumps z=jumps y := reverse_jump_count (m:=m+2) y
    have hi : (⟨m+1,by omega⟩ : Fin (m+3)).rev=j := Fin.ext (by simp; omega)
    have hj : (⟨m+2,by omega⟩ : Fin (m+3)).rev=i := Fin.ext (by simp; omega)
    have he : z ⟨m+1,by omega⟩=z ⟨m+2,by omega⟩ := by
      simpa only [z,hi,hj] using hpair.symm
    have h := (terminal_trim_bound z he).1
    rw [hRev] at h
    apply hStart
    refine ⟨?_,?_⟩
    · convert he using 2 <;> apply Fin.ext <;> simp <;> omega
    · change 4*d-9 ≤ jumps (fun a : Fin (m+1) => z (a.castAdd 2))
      omega
  let p := i.val-1
  let q := n-i.val-3
  have hp : p+1=i.val := by dsimp [p]; omega
  have he : n=(p+1)+2+(q+1) := by dsimp [q]; have := j.isLt; omega
  let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun a => y (Fin.cast he.symm a)
  have hpair' : z ⟨p+1,by omega⟩=z ⟨p+2,by omega⟩ := by
    have hi : (Fin.cast he.symm ⟨p+1,by omega⟩ : Fin n)=i := Fin.ext hp
    have hj : (Fin.cast he.symm ⟨p+2,by omega⟩ : Fin n)=j := Fin.ext (by simp; omega)
    simpa only [z,hi,hj] using hpair
  have hcast {a b : ℕ} (h : a=b) (w : Fin a → Fin 2) :
      jumps (fun i : Fin b => w (Fin.cast h.symm i)) = jumps w := by subst b; rfl
  have hc := trim_count z hpair'
  rw [show jumps z=jumps y from hcast he y] at hc
  apply hInterior
  refine ⟨p,q,he,hpair',?_⟩
  change 4*d-8 ≤ jumps (trim z) ∨
    (4*d-10 ≤ jumps (trim z) ∧ z ⟨p,by omega⟩=z ⟨p+3,by omega⟩)
  split at hc
  · rename_i h
    exact Or.inr ⟨by omega,h.2⟩
  · exact Or.inl (by omega)

end FlatPairSelection

namespace FlatPairSelection

open Finset OMA.S_mo_491521

private theorem four_equal_of_long {m : ℕ} (y : Fin (m+1) → Fin 2)
    (hlong : 3 * (jumps y + 1) < (m + 1)) :
    ∃ a : ℕ, ∃ ha : a + 3 < (m + 1), ∀ i : Fin 3,
      y ⟨a+i.val,by have := i.isLt; omega⟩=
        y ⟨a+i.val+1,by have := i.isLt; omega⟩ := by
  classical
  by_contra! h
  let E := (univ : Finset (Fin m)).filter (fun i => y i.castSucc≠y i.succ)
  have hc : E.card=jumps y := by
    rw [R5Endpoint.R5PathEdges.adjacent_sum]
    simp only [E,card_filter]
  have pick (a : Fin (m/3)) : ∃ b : Fin m, b ∈ E ∧ 3*a.val ≤ b.val ∧ b.val < 3*a.val+3 := by
    have ha : a.val < m/3 := a.isLt
    obtain ⟨j,hj⟩ := h (3*a.val) (by omega)
    have hlt := j.isLt
    refine ⟨⟨3*a.val+j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,hj⟩, ?_, ?_⟩
    · change 3*a.val ≤ 3*a.val+j.val
      omega
    · change 3*a.val+j.val < 3*a.val+3
      omega
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b e
    have E' := congrArg Fin.val e
    have ha := (hf a).2
    have hb := (hf b).2
    exact Fin.ext (by omega)
  have hi : univ.image f ⊆ E := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact (hf a).1
  have hle := card_le_card hi
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,hc] at hle
  omega

private theorem long_high_transition_domain {n d : ℕ} (hn : 2*d+2<n)
    (y : Fin n → Fin 2)
    (hInterior : ¬ ∃ p q : ℕ, ∃ e : n=(p+1)+2+(q+1),
      let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast e.symm i)
      let v := trim z
      z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ ∧
        4*d-10 ≤ jumps v ∧ z ⟨p,by omega⟩ = z ⟨p+3,by omega⟩) :
    4*d-10 ≤ jumps y → n ≤ 3*(jumps y+1) := by
  intro hJ
  by_contra! hl
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨p,hp,hf⟩ := four_equal_of_long y hl
  let q := m-(p+3)
  have e : m+1=(p+1)+2+(q+1) := by dsimp [q]; omega
  let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast e.symm i)
  have h₀ : z ⟨p,by omega⟩ = z ⟨p+1,by omega⟩ := hf ⟨0,by decide⟩
  have h₁ : z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ := hf ⟨1,by decide⟩
  have h₂ : z ⟨p+2,by omega⟩ = z ⟨p+3,by omega⟩ := hf ⟨2,by decide⟩
  have hcast {a b : ℕ} (h : a=b) (w : Fin a → Fin 2) :
      jumps (fun i : Fin b => w (Fin.cast h.symm i)) = jumps w := by subst b; rfl
  have hc := trim_count z h₁
  rw [show jumps z=jumps y from hcast e y] at hc
  simp only [h₀,ne_eq,not_true_eq_false,false_and,if_false,Nat.add_zero] at hc
  exact hInterior ⟨p,q,e,h₁,hc ▸ hJ,h₀.trans (h₁.trans h₂)⟩

end FlatPairSelection

namespace ThirdDiagonal
open Finset OMA.S_mo_491521 R5Endpoint R5Endpoint.RunCounts R5Endpoint.RunCounts.Deletion R5Endpoint.InteriorTransfer

private def rightPrefixTwo {n : ℕ} (y : Word n) : Word (n-2) :=
  fun a=>y ⟨a.val,by have := a.isLt; omega⟩

private theorem outsideBall_zero_eq_one {n k d : ℕ} :
    outsideBall n k d (fun _=>0) = outsideBall n k d (fun _=>1) := by
  symm
  simpa using outside_complement (n:=n) (k:=k) (d:=d) (fun _=>0)


private def DiagonalStep {n : ℕ} (d : ℕ) (y : Word n) : Prop :=
  ∃ u : Word (n-1), ∃ v : Word (n-2),
    outsideBall (n-1) (2*d-3) d u + outsideBall (n-2) (2*(d-1)-3) (d-1) v + outsideBall n (2*d-3) d (fun _=>1) ≤
      outsideBall n (2*d-3) d y + outsideBall (n-1) (2*d-3) d (fun _=>1) +
        outsideBall (n-2) (2*(d-1)-3) (d-1) (fun _=>1)

private theorem diagonal_step_cast {n n' d : ℕ} (h : n=n') (y : Word n)
    (hs : DiagonalStep d (fun i : Fin n' => y (i.cast h.symm))) : DiagonalStep d y := by
  subst n'
  exact hs

private theorem diagonal_step_of_reverse {n d : ℕ} (y : Word n)
    (hs : DiagonalStep d (reverseWord n y)) : DiagonalStep d y := by
  obtain ⟨u,v,h⟩ := hs
  refine ⟨u,v,?_⟩
  simpa only [reverseWord,Equiv.coe_fn_mk,outside_reverse] using h

private theorem jumps_cast {n m : ℕ} (h : n = m) (y : Word m) :
    jumps (fun i : Fin n => y (i.cast h)) = jumps y := by
  subst m
  rfl

private theorem terminal_large_cut_comparison {m d : ℕ} (y : Word (m+3))
    (hd : 4 ≤ d) (hn : 2*d+2 < m+3)
    (hpair : y ⟨m+1, by omega⟩ = y ⟨m+2, by omega⟩)
    (hjump : largeShell (m+1) d (jumps (rightPrefixTwo y))) :
    DiagonalStep d y := by
  let v : Word (m+1) := rightPrefixTwo y
  let b := y ⟨m+1, by omega⟩
  let x : Word (m+1) := fun i => v i+b
  let u : Word (m+2) := fun i => oneEndpoint x i+b
  have twice (a : Fin 2) : a+a = 0 := by fin_cases a <;> decide
  have hb := twice b
  have hj : jumps x = jumps v := by unfold jumps; simp only [x, add_same_ne]
  have h2 : twoEndpoint x = fun i => y i+b := by
    funext i
    refine Fin.addCases (m:=m+1) (n:=2) (fun j => ?_) (fun j => ?_) i
    · rw [twoEndpoint, Fin.append_left]
      rfl
    · rw [twoEndpoint, Fin.append_right]
      fin_cases j
      · change (0 : Fin 2) = b+b
        exact hb.symm
      · have hp : y ((1 : Fin 2).natAdd (m+1)) = b := hpair.symm
        change (0 : Fin 2) = y ((1 : Fin 2).natAdd (m+1))+b
        rw [hp]
        exact hb.symm
  have hcomp := terminal_third_large_comparison x hd (by omega) (by rw [hj]; exact hjump)
  rw [h2,shift_outside] at hcomp
  simp only [outsideBall_zero_eq_one, x, shift_outside] at hcomp
  apply use_deleted_lengths y (by omega) (by omega) u v
  dsimp only [u]
  rw [shift_outside]
  exact hcomp

private theorem large_third_step_interior {p q d : ℕ} (y : Word ((p+1)+2+(q+1)))
    (hd : 4 ≤ d) (hm : d ≤ (p+1)+(q+1))
    (hp : y ⟨p+1,by omega⟩ = y ⟨p+2,by omega⟩)
    (hj : largeShell ((p+1)+(q+1)) d (jumps (cutWord y (p+1) 2 (by omega) : Word ((p+1)+(q+1))))) :
    DiagonalStep d y := by
  refine use_deleted_lengths (a:=(p+1)+1+(q+1)) (b:=(p+1)+(q+1))
    y (by omega) (by omega) (cutWord y (p+1) 1 (by omega))
    (cutWord y (p+1) 2 (by omega)) ?_
  apply extend_pair (k:=2*d-3) (k':=2*(d-1)-3) (d:=d) y hp
  intro z hz
  apply interior_third_large_comparison z hd hm
  have hgl := funext hz
  rw [hgl]
  let v : Word ((p+1)+(q+1)) := cutWord y (p+1) 2 (by omega)
  generalize y ⟨p+1,by omega⟩ = b
  have hEq (a c : Fin 2) : (a+b ≠ c+b) ↔ a ≠ c :=
    ⟨fun h e => h (congrArg (·+b) e),fun h e => h (add_right_cancel e)⟩
  simpa only [largeShell, jumps, hEq] using hj


private theorem r5_h1_shell_cut {n d : ℕ} (hd : 4 ≤ d) (hn : 2*d+2 < n)
    (y : Word n) (hf : ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j)
    (hJ : (25 ≤ d ∧ n ≤ 12*(d-2) ∧ 4*d-10 ≤ jumps y) ∨
      (8 ≤ jumps y ∧ sparseLength (d-2) (jumps y)+2 ≤ n)) : DiagonalStep d y := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
  obtain ⟨i,j,hij,hpair⟩ := hf
  by_cases hEnd : j.val=m+2
  · have ei : i=(⟨m+1,by omega⟩ : Fin (m+3)) := Fin.ext (by change i.val=m+1; omega)
    have ej : j=(⟨m+2,by omega⟩ : Fin (m+3)) := Fin.ext hEnd
    have hR : y ⟨m+1,by omega⟩=y ⟨m+2,by omega⟩ := ei ▸ ej ▸ hpair
    have hj := FlatPairSelection.terminal_trim_bound y hR
    change jumps y ≤ jumps (rightPrefixTwo y)+1 ∧ _ at hj
    exact terminal_large_cut_comparison y hd hn hR (largeShell_after_cut hJ (by have := hj.1; omega) hj.2)
  by_cases hStart : i.val=0
  · have ei : i=0 := Fin.ext hStart
    have ej : j=(⟨1,by omega⟩ : Fin (m+3)) := Fin.ext (by change j.val=1; omega)
    let z := reverseWord (m+3) y
    have ez₁ : (⟨m+1,by omega⟩ : Fin (m+3)).rev=⟨1,by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    have ez₂ : (⟨m+2,by omega⟩ : Fin (m+3)).rev=0 := by
      apply Fin.ext
      simp only [Fin.val_rev,Fin.val_zero]
      omega
    have hZ : z ⟨m+1,by omega⟩=z ⟨m+2,by omega⟩ := by
      change y (⟨m+1,by omega⟩ : Fin (m+3)).rev = y (⟨m+2,by omega⟩ : Fin (m+3)).rev
      rw [ez₁,ez₂,←ei,←ej]
      exact hpair.symm
    have hj := FlatPairSelection.terminal_trim_bound z hZ
    have hz : jumps z=jumps y := reversal_jumps y
    change jumps z ≤ jumps (rightPrefixTwo z)+1 ∧ _ at hj
    exact diagonal_step_of_reverse y (terminal_large_cut_comparison z hd hn hZ
      (largeShell_after_cut hJ (by have := hj.1; omega) (hz ▸ hj.2)))
  have hjmax : j.val < m+2 := by have := j.isLt; omega
  let p := i.val-1
  let q := m+3-(p+4)
  have ep : p+1=i.val := by dsimp only [p]; omega
  have ej : p+2=j.val := by omega
  have he : m+3=(p+1)+2+(q+1) := by dsimp only [q]; omega
  let z : Word ((p+1)+2+(q+1)) := fun i=>y (Fin.cast he.symm i)
  have hiz : (⟨p+1,by omega⟩ : Fin ((p+1)+2+(q+1))).cast he.symm=i := Fin.ext ep
  have hjz : (⟨p+2,by omega⟩ : Fin ((p+1)+2+(q+1))).cast he.symm=j := Fin.ext ej
  have hzP : z ⟨p+1,by omega⟩=z ⟨p+2,by omega⟩ := by
    dsimp only [z]
    rwa [hiz,hjz]
  have hzJ : jumps z=jumps y := jumps_cast he.symm y
  let v : Word ((p+1)+(q+1)) := FlatPairSelection.trim z
  have hV : largeShell ((p+1)+(q+1)) d (jumps v) := by
    have hn' : m+3-2=(p+1)+(q+1) := by omega
    refine (congrArg (fun N => largeShell N d (jumps v)) hn') ▸ largeShell_after_cut hJ ?_ ?_
    all_goals
      have h := FlatPairSelection.trim_count z hzP
      change jumps z=jumps v+_ at h
      split at h <;> omega
  exact diagonal_step_cast he y (large_third_step_interior z hd (by omega) hzP hV)

end ThirdDiagonal

namespace OMA.R_mo_491521_R5

open Finset OMA.S_mo_491521
open R5Endpoint.RunCounts.Deletion (longSparseCenter)

def H1 : Prop :=
  let F (n k d : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d ∧ k < jumps x)).card
  ∀ (n d : ℕ), 4 ≤ d → ∀ (hn : 2*d+2 < n) (y : Fin n → Fin 2),
    jumps y < 4*d-8 → (4*d-10 ≤ jumps y → n ≤ 3*(jumps y+1)) →
    (¬ (y ⟨n-2,by omega⟩ = y ⟨n-1,by omega⟩ ∧
      (let v : Fin (n-2) → Fin 2 := fun a => y ⟨a.val,by have := a.isLt; omega⟩
       4*d-8 ≤ jumps v ∨
        (4 ≤ d ∧ 4*d-9 ≤ jumps v) ∨ (∃ c : Fin 2, ∀ a : Fin (n-2), v a=c) ∨ (d=3)))) →
    (¬ (y (⟨n-2,by omega⟩ : Fin n).rev = y (⟨n-1,by omega⟩ : Fin n).rev ∧
      (let v : Fin (n-2) → Fin 2 := fun a => y (⟨a.val,by have := a.isLt; omega⟩ : Fin n).rev
       4*d-8 ≤ jumps v ∨
        (4 ≤ d ∧ 4*d-9 ≤ jumps v) ∨ (∃ c : Fin 2, ∀ a : Fin (n-2), v a=c) ∨ (d=3)))) →
    (¬ (∃ p q : ℕ, ∃ h : n=(p+1)+2+(q+1),
      let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast h.symm i)
      let v : Fin ((p+1)+(q+1)) → Fin 2 :=
        fun i => z ⟨i.val+(if i.val<p+1 then 0 else 2),by have := i.isLt; split <;> omega⟩
      z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ ∧
      (4*d-8 ≤ jumps v ∨ (4 ≤ d ∧ 4*d-10 ≤ jumps v ∧ z ⟨p,by omega⟩=z ⟨p+3,by omega⟩) ∨ (d=3 ∧ z ⟨p,by omega⟩=z ⟨p+3,by omega⟩ ∧
        (jumps v=3 ∨ (jumps v=2 ∧ ∀ i : Fin (p+1+q), v i.castSucc≠v i.succ → i.val=0 ∨ i.val+1=p+1+q)))))) →
    (∃ i j : Fin n, j.val = i.val+1 ∧ y i=y j) →
    2 ≤ jumps y →
    (¬ ((25 ≤ d ∧ (jumps y = 4*d-9 ∨ jumps y = 4*d-10)) ∨ longSparseCenter n d (jumps y))) →
    ∃ i j : Fin n, j.val = i.val+1 ∧ y i = y j ∧
    ∃ u : Fin (n-1) → Fin 2, ∃ v : Fin (n-2) → Fin 2,
      (∀ a : Fin (n-1), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 1) ∧ u a = y b) ∧
      (∀ a : Fin (n-2), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 2) ∧ v a = y b) ∧
      F (n-1) (2*d-3) d u + F (n-2) (2*(d-1)-3) (d-1) v + F n (2*d-3) d (fun _ => 1) ≤
        F n (2*d-3) d y + F (n-1) (2*d-3) d (fun _ => 1) +
          F (n-2) (2*(d-1)-3) (d-1) (fun _ => 1)

def H2 : Prop :=
  let F (n k d : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d ∧ k < jumps x)).card
  ∀ (n k d : ℕ), 2 ≤ k → k+4 ≤ 2*d → ∀ (hn : 2*d+1 < n) (y : Fin n → Fin 2),
    (¬ (y ⟨n-2,by omega⟩ = y ⟨n-1,by omega⟩ ∧
      (let v : Fin (n-2) → Fin 2 := fun a=>y ⟨a.val,by have := a.isLt; omega⟩
       k+2*(d-2) ≤ jumps v))) →
    (¬ (y (⟨n-2,by omega⟩ : Fin n).rev = y (⟨n-1,by omega⟩ : Fin n).rev ∧
      (let v : Fin (n-2) → Fin 2 := fun a=>y (⟨a.val,by have := a.isLt; omega⟩ : Fin n).rev
       k+2*(d-2) ≤ jumps v))) →
    (¬ (∃ p q : ℕ, ∃ h : n=(p+1)+2+(q+1),
      let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast h.symm i)
      let v : Fin ((p+1)+(q+1)) → Fin 2 :=
        fun i => z ⟨i.val+(if i.val<p+1 then 0 else 2),by have := i.isLt; split <;> omega⟩
      z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ ∧
      (k+2*(d-2) < jumps v ∨ (k+2*(d-2) ≤ jumps v+1 ∧
        z ⟨p,by omega⟩=z ⟨p+3,by omega⟩)))) →
    (∃ i j : Fin n, j.val = i.val+1 ∧ y i=y j) →
    ∃ i j : Fin n, j.val = i.val+1 ∧ y i = y j ∧
    ∃ u : Fin (n-1) → Fin 2, ∃ v : Fin (n-2) → Fin 2,
      (∀ a : Fin (n-1), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 1) ∧ u a = y b) ∧
      (∀ a : Fin (n-2), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 2) ∧ v a = y b) ∧
      F (n-1) k d u + F (n-2) (k-2) (d-1) v + F n k d (fun _ => 1) ≤
        F n k d y + F (n-1) k d (fun _ => 1) + F (n-2) (k-2) (d-1) (fun _ => 1)

def H3 : Prop :=
  (∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d < n →
    (k ≤ 1 ∨ 2*d ≤ k+2 ∨ n=2*d+1 ∨ (n=2*d+2 ∧ k=2*d-3) ∨
      ¬ (∃ i j : Fin n, j.val = i.val+1 ∧ y i=y j)) →
    volume n k d y ≤ volume n k d (fun _ => 1)) ∧
  (∀ (m : ℕ) (y : Fin (m+1) → Fin 2), 6 ≤ m+1 →
    m+1-3 ≤
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y≤1 ∧ 3≤jumps x)).card +
      (univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y=2 ∧ jumps x=3 ∧ x (Fin.last m)=1)).card)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_491521.main := by
  intro diagonal lower boundary
  let B (n d : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d)).card
  let F (n k d : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d ∧ k < jumps x)).card
  have hB (n d : ℕ) (y : Fin n → Fin 2) : B n d y = B n d (fun _=>1) := by
    let s (i : Fin n) := 1-y i
    let E : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
      ⟨fun x i => x i+s i, fun x i => x i-s i,
       fun x => by funext i; simp,fun x => by funext i; simp⟩
    have hE : E y=(fun _=>1) := by
      funext i
      change y i+(1-y i)=1
      abel
    have hD (x : Fin n → Fin 2) : hammingDist (E x) (E y)=hammingDist x y :=
      hammingDist_comp (fun i a => a+s i) (fun _ _ _ h => add_right_cancel h)
    apply card_equiv E
    intro x
    simp only [mem_filter,mem_univ,true_and,←hE,hD]
  have hsum (n k d : ℕ) (y : Fin n → Fin 2) : volume n k d y+F n k d y=B n d y := by
    let A := univ.filter (fun x : Fin n → Fin 2 => hammingDist x y≤d)
    have h := card_filter_add_card_filter_not (s:=A) (fun x => jumps x≤k)
    simpa [A,B,F,volume,filter_filter,not_le,and_comm] using h
  have hiff (n k d : ℕ) (y : Fin n → Fin 2) :
      volume n k d y ≤ volume n k d (fun _=>1) ↔ F n k d (fun _=>1) ≤ F n k d y := by
    have ha := hsum n k d y
    have hb := hsum n k d (fun _=>1)
    rw [hB] at ha
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k d y hk hd
    by_cases hb : k ≤ 1 ∨ 2*d ≤ k+2 ∨ n=2*d+1 ∨ (n=2*d+2 ∧ k=2*d-3) ∨
        ¬ (∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j)
    · exact boundary.1 n k d y hk hd hb
    have hf : ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j := by tauto
    have hs1 : ¬ k ≤ 1 := fun h => hb (Or.inl h)
    have hs2 : ¬ 2*d ≤ k+2 := fun h => hb (Or.inr (Or.inl h))
    have hn : n ≠ 2*d+1 := fun h => hb (Or.inr (Or.inr (Or.inl h)))
    have hstep : ∃ u : Fin (n-1) → Fin 2, ∃ v : Fin (n-2) → Fin 2,
        F (n-1) k d u + F (n-2) (k-2) (d-1) v + F n k d (fun _=>1) ≤
          F n k d y + F (n-1) k d (fun _=>1) + F (n-2) (k-2) (d-1) (fun _=>1) := by
      by_cases hdiag : k=2*d-3
      · have he : n ≠ 2*d+2 := fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hdiag⟩))))
        have hn' : 2*d+2<n := by omega
        by_cases hl : y ⟨n-2,by omega⟩ = y ⟨n-1,by omega⟩ ∧
      (let v : Fin (n-2) → Fin 2 := fun a => y ⟨a.val,by have := a.isLt; omega⟩
       4*d-8 ≤ jumps v ∨
        (4 ≤ d ∧ 4*d-9 ≤ jumps v) ∨ (∃ c : Fin 2, ∀ a : Fin (n-2), v a=c) ∨ (d=3))
        · obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
          have hD : 3 ≤ d := by omega
          have e := R5Endpoint.endpoint_compare_r5 y hD hn' boundary.2 hl.1 hl.2
          rw [hdiag,show (2*d-3)-2=2*(d-1)-3 by omega]
          exact ⟨_,_,e⟩
        · by_cases hleft : y (⟨n-2,by omega⟩ : Fin n).rev = y (⟨n-1,by omega⟩ : Fin n).rev ∧
      (let v : Fin (n-2) → Fin 2 := fun a => y (⟨a.val,by have := a.isLt; omega⟩ : Fin n).rev
       4*d-8 ≤ jumps v ∨
        (4 ≤ d ∧ 4*d-9 ≤ jumps v) ∨ (∃ c : Fin 2, ∀ a : Fin (n-2), v a=c) ∨ (d=3))
          · obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
            let z : Fin (m+3) → Fin 2 := fun i => y i.rev
            have hD : 3 ≤ d := by omega
            have e := R5Endpoint.endpoint_compare_r5 z hD hn' boundary.2 hleft.1 hleft.2
            have e' := R5Endpoint.transfer_left_delete y e
            rw [hdiag,show (2*d-3)-2=2*(d-1)-3 by omega]
            exact ⟨_,_,e'⟩
          · by_cases hin : ∃ p q : ℕ, ∃ h : n=(p+1)+2+(q+1),
                let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast h.symm i)
                let v : Fin ((p+1)+(q+1)) → Fin 2 :=
                  fun i => z ⟨i.val+(if i.val<p+1 then 0 else 2),by have := i.isLt; split <;> omega⟩
                z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ ∧
                (4*d-8 ≤ jumps v ∨ (4 ≤ d ∧ 4*d-10 ≤ jumps v ∧ z ⟨p,by omega⟩=z ⟨p+3,by omega⟩) ∨ (d=3 ∧ z ⟨p,by omega⟩=z ⟨p+3,by omega⟩ ∧
        (jumps v=3 ∨ (jumps v=2 ∧ ∀ i : Fin (p+1+q), v i.castSucc≠v i.succ → i.val=0 ∨ i.val+1=p+1+q))))
            · obtain ⟨p,q,rfl,hpair,hJ⟩ := hin
              have hD : 3 ≤ d := by omega
              have e := R5Endpoint.InteriorTransfer.interior_release_diagonal y hD hn' hpair hJ
              rw [hdiag,show (2*d-3)-2=2*(d-1)-3 by omega]
              exact R5Endpoint.use_deleted_lengths y (by omega) (by omega) _ _ e
            · have h4 : 4 ≤ d := by
                by_contra! hlow
                have h3 : d=3 := by omega
                subst d
                obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
                have hR : y ⟨m-1,by omega⟩ ≠ y ⟨m,by omega⟩ := by
                  intro he
                  apply hl
                  refine ⟨?_,Or.inr (Or.inr (Or.inr rfl))⟩
                  convert he using 2 <;> apply Fin.ext <;> simp <;> omega
                have hL : y ⟨0,by omega⟩ ≠ y ⟨1,by omega⟩ := by
                  intro he
                  apply hleft
                  refine ⟨?_,Or.inr (Or.inr (Or.inr rfl))⟩
                  have h₀ : (⟨m+1-2,by omega⟩ : Fin (m+1)).rev = ⟨1,by omega⟩ := by
                    apply Fin.ext
                    simp
                    omega
                  have h₁ : (⟨m+1-1,by omega⟩ : Fin (m+1)).rev = ⟨0,by omega⟩ := by
                    apply Fin.ext
                    simp
                  rw [h₀,h₁]
                  exact he.symm
                obtain ⟨p,q,e,hpair,hJ⟩ := FlatPairSelection.choose y (by omega) hL hR hf
                refine hin ⟨p,q,e,hpair,?_⟩
                rcases hJ with h | ⟨hG,hJ⟩
                · exact Or.inl h
                · exact Or.inr (Or.inr ⟨rfl,hG,hJ⟩)
              have hJ : jumps y < 4*d-8 :=
                FlatPairSelection.high_transition_domain h4 hn' y
                  (fun ⟨hpair,hJ⟩ => hl ⟨hpair,Or.inr (Or.inl ⟨h4,hJ⟩)⟩)
                  (fun ⟨hpair,hJ⟩ => hleft ⟨hpair,Or.inr (Or.inl ⟨h4,hJ⟩)⟩)
                  (by
                    rintro ⟨p,q,e,hpair,h | ⟨h,he⟩⟩
                    · exact hin ⟨p,q,e,hpair,Or.inl h⟩
                    · exact hin ⟨p,q,e,hpair,Or.inr (Or.inl ⟨h4,h,he⟩)⟩) hf
              have hLength := FlatPairSelection.long_high_transition_domain (d:=d) hn' y (by
                rintro ⟨p,q,e,hpair,hj',he⟩
                exact hin ⟨p,q,e,hpair,Or.inr (Or.inl ⟨h4,hj',he⟩)⟩)
              by_cases hLow : 2 ≤ jumps y
              · by_cases hlarge : (25 ≤ d ∧ (jumps y = 4*d-9 ∨ jumps y = 4*d-10)) ∨ longSparseCenter n d (jumps y)
                · obtain ⟨u,v,h⟩ := ThirdDiagonal.r5_h1_shell_cut h4 hn' y hf (by
                    rcases hlarge with ⟨hd,hj⟩|hLong
                    · have hnBound := hLength (by omega)
                      exact Or.inl ⟨hd,by omega,by omega⟩
                    · exact Or.inr hLong)
                  refine ⟨u,v,?_⟩
                  rwa [hdiag,show (2*d-3)-2=2*(d-1)-3 by omega]
                · obtain ⟨_,_,_,_,u,v,_,_,h⟩ := diagonal n d h4 hn' y hJ hLength hl hleft hin hf hLow hlarge
                  refine ⟨u,v,?_⟩
                  rwa [hdiag,show (2*d-3)-2=2*(d-1)-3 by omega]
              · obtain ⟨u,v,h⟩ :=
                  R5Endpoint.InteriorTransfer.r5_h1_low_jumps (by omega) hn' y (by omega) hf
                refine ⟨u,v,?_⟩
                rwa [hdiag,show (2*d-3)-2=2*(d-1)-3 by omega]
      · have hn' : 2*d+1<n := by omega
        by_cases hl : y ⟨n-2,by omega⟩ = y ⟨n-1,by omega⟩ ∧
      (let v : Fin (n-2) → Fin 2 := fun a=>y ⟨a.val,by have := a.isLt; omega⟩
       k+2*(d-2) ≤ jumps v)
        · obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
          have e := R5Endpoint.endpoint_compare_r5_high y (by omega) (by omega) hn' hl.1 hl.2
          exact ⟨_,_,e⟩
        · by_cases hleft : y (⟨n-2,by omega⟩ : Fin n).rev = y (⟨n-1,by omega⟩ : Fin n).rev ∧
      (let v : Fin (n-2) → Fin 2 := fun a=>y (⟨a.val,by have := a.isLt; omega⟩ : Fin n).rev
       k+2*(d-2) ≤ jumps v)
          · obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
            let z : Fin (m+3) → Fin 2 := fun i => y i.rev
            have e := R5Endpoint.endpoint_compare_r5_high z (by omega) (by omega) hn' hleft.1 hleft.2
            exact ⟨_,_,R5Endpoint.transfer_left_delete y e⟩
          · by_cases hin : ∃ p q : ℕ, ∃ h : n=(p+1)+2+(q+1),
                let z : Fin ((p+1)+2+(q+1)) → Fin 2 := fun i => y (Fin.cast h.symm i)
                let v : Fin ((p+1)+(q+1)) → Fin 2 :=
                  fun i => z ⟨i.val+(if i.val<p+1 then 0 else 2),by have := i.isLt; split <;> omega⟩
                z ⟨p+1,by omega⟩ = z ⟨p+2,by omega⟩ ∧
                (k+2*(d-2) < jumps v ∨ (k+2*(d-2) ≤ jumps v+1 ∧
                  z ⟨p,by omega⟩=z ⟨p+3,by omega⟩))
            · obtain ⟨p,q,rfl,hpair,hJ⟩ := hin
              have e := R5Endpoint.InteriorTransfer.interior_release_high y
                (by omega) (by omega) hpair hJ
              exact R5Endpoint.use_deleted_lengths y (by omega) (by omega) _ _ e
            · obtain ⟨_,_,_,_,u,v,_,_,h⟩ := lower n k d (by omega) (by omega) hn' y hl hleft hin hf
              exact ⟨u,v,h⟩
    obtain ⟨u,v,h⟩ := hstep
    have hU := (hiff _ _ _ u).mp (ih (n-1) (by omega) k d u (by omega) (by omega))
    have hV := (hiff _ _ _ v).mp (ih (n-2) (by omega) (k-2) (d-1) v (by omega) (by omega))
    exact (hiff _ _ _ y).mpr (by omega)

end OMA.R_mo_491521_R5
