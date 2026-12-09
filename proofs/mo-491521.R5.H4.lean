import OMAReductions.R_mo_491521_R5
import Mathlib

/- The guarded cut follows the existing R5 geometry and the transition identities
from Rainbows4Blood's R2. The new residual bound counts
an isolated outer layer, an outer layer with one adjacent pair, and an inner layer. -/
namespace R5FourFlat

/-- Count every pair touching a double-change site or a cut guard, and pay
for the two adjacent-error layers with the unused Pascal mass. -/
theorem pair_budget (n J D S : ℕ) (hJ : 4≤J) (hJ' : J≤5) (hD : D≤J-1)
    (hS : S≤2*J+2-D) (hn : (if J=4 then 22 else 26)≤n) :
    S.choose 2 - (S-(D+2)).choose 2 + 3*S ≤ 3*(n-6) := by
  interval_cases J <;> interval_cases D <;> interval_cases S <;>
    norm_num [Nat.choose] at hn ⊢ <;> omega


end R5FourFlat


namespace R5RadiusFive

/-- The sharp three-error-shell coefficient bound for centers with two or three transitions. -/
theorem mark_budget (N J D : Nat) (hJ : 2≤J) (hJ' : J≤3) (hD : D≤J-1)
    (hN : (if J=2 then 29 else 39)≤N) :
    (2*J+2-2*D).choose 2*(N-2) + (2*J+2-D)*(4*N-6) ≤
      (4-D)*(N-5).choose 2 := by
  have hp := Nat.choose_succ_right_eq (N-5) 1
  rw [Nat.choose_one_right,show N-5-1=N-6 by omega] at hp
  apply Nat.le_of_mul_le_mul_right (c:=2) _ (by decide)
  rw [Nat.mul_assoc,hp]
  have hreg {B : Nat} (hB : B≤N) :
      ∃ t : Nat, N=B+t := ⟨N-B,by omega⟩
  interval_cases J <;> interval_cases D <;> norm_num [Nat.choose] at hN ⊢
  all_goals
    obtain ⟨t,ht⟩ := hreg hN
    rw [ht]
    have hprod : 0≤t*t := Nat.zero_le _
    first
    | have hA : 29+t-2 = 27+t := by omega
      have hB : 4*(29+t)-6 = 110+4*t := by omega
      have hC : 29+t-5 = 24+t := by omega
      have hD' : 29+t-6 = 23+t := by omega
      rw [hA,hB,hC,hD']
      nlinarith only [hprod, Nat.zero_le t]
    | have hA : 39+t-2 = 37+t := by omega
      have hB : 4*(39+t)-6 = 150+4*t := by omega
      have hC : 39+t-5 = 34+t := by omega
      have hD' : 39+t-6 = 33+t := by omega
      rw [hA,hB,hC,hD']
      nlinarith only [hprod, Nat.zero_le t]


end R5RadiusFive

namespace H1Aux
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

private def adjacentErrors {m : ℕ} (x y : Fin (m+1) → Fin 2) (i : Fin m) : ℕ :=
  if x i.castSucc ≠ y i.castSucc ∧ x i.succ ≠ y i.succ then 1 else 0

private def crossedFlat {m : ℕ} (x y : Fin (m+1) → Fin 2) (i : Fin m) : ℕ :=
  if y i.castSucc = y i.succ ∧ x i.castSucc ≠ x i.succ then 1 else 0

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

end HammingLocal

end

section

open Finset OMA.S_mo_491521 R5PathEdges HammingLocal

namespace HammingBlock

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

end RunCounts

end

section

open Nat

namespace AlternatingArithmetic

open Finset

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

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

private def paddedJumps {m : ℕ} (a b : Fin 2) (x : Fin (m+1) → Fin 2) : ℕ :=
  jumps x + (if x 0 ≠ a then 1 else 0) + (if x (Fin.last m) ≠ b then 1 else 0)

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

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

end RunCounts

end

section

open OMA.S_mo_491521 R5PathEdges HammingLocal

namespace RunCounts

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

private abbrev N (p q r : ℕ) := (p+1)+(q+1)+r

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges HammingBlock HammingLocal

namespace RunCounts

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges HammingLocal

namespace RunCounts

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

private def single (a : Fin 2) : Word 1 := fun _ => a

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

end RunCounts

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts

end RunCounts

end

section

open Finset OMA.S_mo_491521

namespace RunCounts

end RunCounts

end

section

namespace RunCounts.ThreeShell

private def near (u : ℤ) : Prop := u = 1 ∨ u = -1

private def excess (u v e f : ℤ) : Prop :=
  (v = 2*e+1 ∨ v = 2*e-1) ∧ (u = -2*f+1 ∨ u = -2*f-1)

end RunCounts.ThreeShell

end

section

open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [DecidableEq α]

end RunCounts.ThreeShell

end

section

open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [DecidableEq α]

end RunCounts.ThreeShell

end

section

open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [LinearOrder α]

private def edge (u e : α → ℤ) (i j : α) : Prop :=
  if i < j then excess (u i) (u j) (e i) (e j)
  else excess (u j) (u i) (e j) (e i)

end RunCounts.ThreeShell

end

section

open Finset

namespace RunCounts.ThreeShell

variable {α : Type} [Fintype α] [LinearOrder α]

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.ThreeShell

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.ThreeShell

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

end RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521

namespace RunCounts.ThreeShell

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

end RunCounts.Deletion

end

section

namespace RunCounts.Deletion

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts.ThreeShell

namespace RunCounts.Deletion

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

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

end RunCounts.Deletion

end

section

open Finset

namespace RunCounts.Deletion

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

private def bad {m : ℕ} (y : Word (m+1)) (r : ℕ) : Finset (Word (m+1)) :=
  univ.filter (fun x => hammingDist x y = r ∧ jumps x ≤ 2*r+1)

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

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts

namespace RunCounts.Deletion

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 RunCounts RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts RunCounts.Deletion RunCounts.ThreeShell

end

section

open Finset OMA.S_mo_491521 R5PathEdges

namespace RunCounts.Deletion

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

open Finset

open scoped BigOperators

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

private def markRate (t : ℕ) : ℕ := if 3≤t then 64 else 240

private theorem choose_shift_le_twice {B q r k : ℕ} (hk : k≤r) (hq : q≤r)
    (hB : 2*r*r ≤ B) : (B+q).choose k ≤ 2*B.choose k := by
  by_cases h0 : k=0
  · simp [h0]
  by_cases hN : B+q=0
  · simp [hN,Nat.choose_eq_zero_of_lt (show 0<k by omega)]
  have hShift := choose_add_upper B q (k-1)
  rw [show k-1+1=k by omega] at hShift
  let X := (B+q).choose k
  let P := (B+q-1).choose (k-1)
  change X ≤ B.choose k+q*P at hShift
  have hRel := Nat.add_one_mul_choose_eq (B+q-1) (k-1)
  rw [show B+q-1+1=B+q by omega,show k-1+1=k by omega] at hRel
  change (B+q)*P=X*k at hRel
  have hQ : 2*q*k ≤ B+q :=
    (show 2*q*k ≤ 2*r*r from Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq) hk).trans (by omega)
  have hCost : 2*(q*P)≤X := by
    apply Nat.le_of_mul_le_mul_left (c:=B+q) _ (by omega)
    calc
      _ = 2*q*((B+q)*P) := by ring
      _ = X*(2*q*k) := by rw [hRel]; ring
      _ ≤ (B+q)*X := by rw [Nat.mul_comm (B+q) X]; exact Nat.mul_le_mul_left _ hQ
  change X ≤ 2*B.choose k
  omega

private def sparseLength (r j : ℕ) : ℕ := r+3+8*j*j*r+2*r*r

private def longSparseCenter (n d j : ℕ) : Prop := 8 ≤ j ∧ sparseLength (d-2) j+2 ≤ n

private def guardedLength (n r j : ℕ) : Prop :=
  sparseLength r (j+1)+2 ≤ n ∨ r+4+(markRate ((j+4)/4)+1)*r+2*r*r ≤ n

private def longGuardedCenter (n d j : ℕ) : Prop :=
  4 ≤ j ∧ guardedLength n (d-2) j

private theorem seam_score (a b : Fin 2) (j w r : ℕ)
    (hw : w≤r) (hh : 2*r+1 < j+(if a=0 ∧ b=0 then 2 else 0)) :
    1 ≤ lowResidual (some (isOne a)) (some (isOne b)) j w (2*r+1) (r+2) := by
  fin_cases a <;> fin_cases b <;>
    simp [oneJump,oneDelta,exteriorEdge,edge,isOne,lowResidual,indicator] at hh ⊢ <;>
    split_ifs <;> omega

end RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 RunCounts RunCounts.Deletion

end

section

open Finset OMA.S_mo_491521 R5PathEdges RunCounts RunCounts.Deletion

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

end InteriorTransfer

end

section

open Finset OMA.S_mo_491521 RunCounts RunCounts.Deletion

end

end R5Endpoint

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

end FlatPairSelection

namespace FlatPairSelection

open Finset OMA.S_mo_491521

end FlatPairSelection

namespace ThirdDiagonal

open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.RunCounts _root_.H1Aux.R5Endpoint.RunCounts.Deletion _root_.H1Aux.R5Endpoint.InteriorTransfer

private def resolvedRanges (n d J : ℕ) : Prop :=
  ((12 ≤ d ∧ (J=4*d-9 ∨ J=4*d-10)) ∨ longSparseCenter n d J) ∨ longGuardedCenter n d J

private theorem jumps_cast {n m : ℕ} (h : n = m) (y : Word m) :
    jumps (fun i : Fin n => y (i.cast h)) = jumps y := by
  subst m
  rfl

private theorem six_equal_of_long {m : ℕ} (y : Word (m+1)) (hlong : 5*(jumps y+1)< m+1) :
    ∃ a : ℕ, ∃ ha : a+5< m+1, ∀ i : Fin 5,
      y ⟨a+i.val,by have := i.isLt; omega⟩ = y ⟨a+i.val+1,by have := i.isLt; omega⟩ := by
  classical
  by_contra! h
  have pick (a : Fin (m/5)) : ∃ b : Fin m, b∈changeEdges y ∧ 5*a.val ≤ b.val ∧ b.val < 5*a.val+5 := by
    have ha := a.isLt
    obtain ⟨j,hj⟩ := h (5*a.val) (by omega)
    have hlt := j.isLt
    refine ⟨⟨5*a.val+j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,?_⟩
    change 5*a.val ≤ 5*a.val+j.val ∧ 5*a.val+j.val<5*a.val+5
    omega
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b e
    have E := congrArg Fin.val e
    have ha := (hf a).2
    have hb := (hf b).2
    exact Fin.ext (by omega)
  have hs : univ.image f ⊆ changeEdges y := by
    rintro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact (hf a).1
  have hc := card_le_card hs
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,changeEdges_card] at hc
  omega

private theorem flat_guard {m : ℕ} (v : Word (m+1)) (i j : Fin m)
    (he : i.succ=j.castSucc) (hl : v i.castSucc=v i.succ) (hr : v j.castSucc=v j.succ) :
    i.succ∉leftChanges v∪rightChanges v := by
  intro hm
  rcases mem_union.mp hm with h|h
  · exact ((mem_leftChanges v i).mp h) hl
  · rw [he] at h
    exact ((mem_rightChanges v j).mp h) hr

end ThirdDiagonal

-- LowLayerArithmetic

namespace LowTransition

private def markCap (J D : ℕ) : ℕ := 2*J+2-D
private def gapRate (J : ℕ) : ℕ := if J=2 then 17 else 32
private def gapTwo (J : ℕ) : ℕ := if J=2 then 13 else 33

private theorem mark_coeff {J D r : ℕ} (hJ : 2≤J) (hj : J≤3)
    (hD : D≤J-1) (hr : 3≤r) :
    (markCap J D).choose 2 + 2*r*markCap J D + 2*markCap J D ≤
      gapRate J*(r+1-D) := by
  interval_cases J <;> interval_cases D <;> norm_num [markCap,gapRate,Nat.choose] <;> omega

private theorem mark_coeff_two {J D : ℕ} (hJ : 2≤J) (hj : J≤3)
    (hD : D≤J-1) :
    (markCap J D).choose 2 + 3*markCap J D ≤ gapTwo J*(3-D) := by
  interval_cases J <;> interval_cases D <;> decide

private theorem paid_layers (r D C P K M G U V : ℕ)
    (hr : 2≤r) (hD : D≤r+1)
    (outer : C+P ≤ G+D*P+M.choose 2*K)
    (adjacent : (r-1)*P ≤ U+2*r*M*K)
    (inner : P ≤ V+2*M*K)
    (cost : (M.choose 2+2*r*M+2*M)*K ≤ (r+1-D)*P) :
    C≤G+U+V := by
  have hsum : (r+1-D)*P+D*P=(r-1)*P+P+P := by
    calc
      _ = (r+1)*P := by rw [← Nat.add_mul,Nat.sub_add_cancel hD]
      _ = _ := by rw [← show r-1+1+1=r+1 by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  simp only [Nat.add_mul] at cost
  omega

private theorem paid_layers_two (D C P M G U V : ℕ)
    (hD : D≤3)
    (outer : C+P ≤ G+D*P+M.choose 2)
    (adjacent : P ≤ U+2*M)
    (inner : P ≤ V+M)
    (cost : M.choose 2+3*M ≤ (3-D)*P) :
    C≤G+U+V := by
  have hsum : (3-D)*P+D*P=3*P := by rw [← Nat.add_mul,Nat.sub_add_cancel hD]
  omega

private theorem choose_gap_with_rate {N r c : ℕ} (hr : 3 ≤ r)
    (hN : r+2+(2*c)*r+2*r*r ≤ N)
    (hShift : (N-2).choose (r-2) ≤ 2*(N-r-2).choose (r-2)) :
    c*(N-2).choose (r-2) ≤ (N-r-2).choose (r-1) := by
  let B := N-r-2
  have h : (2*c)*B.choose (r-2) ≤ B.choose (r-1) := by
    have hrel := Nat.choose_succ_right_eq B (r-2)
    rw [show r-2+1=r-1 by omega] at hrel
    apply Nat.le_of_mul_le_mul_right (c:=r-1) _ (by omega)
    rw [hrel,show (2*c)*B.choose (r-2)*(r-1) = B.choose (r-2)*((2*c)*(r-1)) by ring]
    apply Nat.mul_le_mul_left
    have hq := Nat.mul_le_mul_left (2*r) (show 1≤r by omega)
    rw [Nat.mul_one] at hq
    have hc := Nat.mul_le_mul_left (2*c) (show r-1≤r by omega)
    dsimp only [B]
    omega
  calc
    _ ≤ c*(2*(N-r-2).choose (r-2)) := Nat.mul_le_mul_left _ hShift
    _ = (2*c)*(N-r-2).choose (r-2) := by ring
    _ ≤ _ := h

end LowTransition

-- LowGeometry

open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.R5PathEdges _root_.H1Aux.R5Endpoint.RunCounts

namespace R5Endpoint.RunCounts.Deletion

private def oneDigit {n : ℕ} (x : Word n) (i : Fin n) : ℕ := if x i=1 then 1 else 0

private def adjacentOnes {m : ℕ} (x : Word (m+1)) : ℕ :=
  ∑ i : Fin m, if x i.castSucc=1 ∧ x i.succ=1 then 1 else 0

theorem jumps_weight_deficit {m : ℕ} (x : Word (m+1)) :
    jumps x + 2*adjacentOnes x + (if x 0=1 then 1 else 0) +
      (if x (Fin.last m)=1 then 1 else 0) = 2*hammingDist x (fun _=>0) := by
  have point (i : Fin m) :
      (if x i.castSucc≠x i.succ then 1 else 0) +
        2*(if x i.castSucc=1 ∧ x i.succ=1 then 1 else 0) =
          oneDigit x i.castSucc + oneDigit x i.succ := by
    unfold oneDigit
    generalize x i.castSucc = u
    generalize x i.succ = v
    fin_cases u <;> fin_cases v <;> decide
  have eq := sum_congr rfl (fun i (_ : i ∈ (univ : Finset (Fin m))) => point i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib] at eq
  have hl := Fin.sum_univ_castSucc (oneDigit x)
  have hr := Fin.sum_univ_succ (oneDigit x)
  have hd : hammingDist x (fun _=>0)=∑ i, oneDigit x i := by
    have active (a : Fin 2) : a≠0 ↔ a=1 := by fin_cases a <;> decide
    unfold hammingDist
    rw [card_filter]
    exact sum_congr rfl (fun i _ => if_congr (active (x i)) rfl rfl)
  rw [adjacent_sum,hd]
  dsimp [adjacentOnes]
  change ((∑ i : Fin m, if x i.castSucc≠x i.succ then 1 else 0) +
    2*(∑ i : Fin m, if x i.castSucc=1 ∧ x i.succ=1 then 1 else 0)) +
      oneDigit x 0 + oneDigit x (Fin.last m) = _
  rw [eq]
  omega

private def pinned {N : ℕ} (w : ℕ) (P : Finset (Fin N)) : Finset (Word N) :=
  univ.filter fun x => hammingDist x (fun _=>0)=w ∧ ∀ i∈P, x i≠0

theorem pinned_card {N w : ℕ} (P : Finset (Fin N)) :
    (pinned w P).card ≤ if P.card≤w then (N-P.card).choose (w-P.card) else 0 := by
  classical
  by_cases h : P.card≤w
  · rw [if_pos h]
    have he : pinned w P = marked (fun _=>0) w (univ \ P) P := by
      ext x
      rw [mem_marked,sdiff_union_self_eq_union]
      simp only [pinned,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨hw,hx⟩
        exact ⟨hw,fun i hi => mem_errors.mpr (hx i hi),(subset_univ _).trans subset_union_left⟩
      · rintro ⟨hw,hx,_⟩
        exact ⟨hw,fun i hi => mem_errors.mp (hx hi)⟩
    rw [he]
    simpa only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] using
      marked_card_le (fun _=>0) w (univ \ P) P
  · rw [if_neg h,Nat.le_zero]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_,hw,hpin⟩ := mem_filter.mp hx
    have hSub : P ⊆ (univ.filter fun i => x i≠0) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,hpin i hi⟩
    have hb := card_le_card hSub
    change P.card≤hammingDist x (fun _=>0) at hb
    exact h (hb.trans hw.le)

theorem low_reversal_jumps {m : ℕ} (x : Word (m+1)) :
    jumps (reverseWord (m+1) x)=jumps x := by
  rw [adjacent_sum,adjacent_sum]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp only [reverseWord,Equiv.coe_fn_mk,Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply]
  exact if_congr ne_comm rfl rfl

theorem low_reversal_distance_const {n : ℕ} (x : Word n) (b : Fin 2) :
    hammingDist (reverseWord n x) (fun _=>b)=hammingDist x (fun _=>b) := by
  unfold hammingDist
  apply card_equiv Fin.revPerm
  intro i
  simp only [reverseWord,Equiv.coe_fn_mk,mem_filter,mem_univ,true_and,Fin.revPerm_apply]
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

end R5Endpoint.RunCounts.Deletion

-- LowFixedSite

open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.R5PathEdges _root_.H1Aux.R5Endpoint.RunCounts

namespace R5Endpoint.RunCounts.Deletion

private theorem isolated_around_ones {m r : ℕ} (x : Word (m+1))
    (hW : hammingDist x (fun _ => 0)=r) (hJ : jumps x=2*r) (i : Fin m) :
    ¬ (x i.castSucc=1 ∧ x i.succ=1) := by
  have ht := jumps_weight_deficit x
  rw [hW,hJ] at ht
  intro he
  have h : 1 ≤ adjacentOnes x := by
    unfold adjacentOnes
    simpa only [if_pos he] using
      single_le_sum (f:=fun j : Fin m => if x j.castSucc=1 ∧ x j.succ=1 then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

private theorem append_zero (a b : ℕ) :
    Fin.append (fun _ : Fin a => (0:Fin 2)) (fun _ : Fin b => 0) = fun _ => 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

/-- Two prescribed coordinates, a forced 1 and the zero immediately to
its right, can be erased without changing any other error bits. -/
theorem isolated_interior_site_card {p q r : ℕ} (hr : 2 ≤ r)
    (hn : r+2 ≤ (p+1)+2+(q+1)) :
    (univ.filter fun x : Word ((p+1)+2+(q+1)) =>
      x 0=0 ∧ hammingDist x (fun _ => 0)=r ∧ jumps x=2*r ∧
        x ((0 : Fin 2).natAdd (p+1) |>.castAdd (q+1))=1).card ≤
    (((p+1)+2+(q+1))-r-2).choose (r-1) := by
  classical
  let m := p+1+q
  let E := joinEquiv (p+1) 2 (q+1)
  let side (x : Word ((p+1)+2+(q+1))) : Sides p q := ((E.symm x).1,(E.symm x).2.2)
  let f (x : Word ((p+1)+2+(q+1))) : Word (m+1) := glue (side x)
  let P (x : Word ((p+1)+2+(q+1))) : Prop :=
    x 0=0 ∧ hammingDist x (fun _ => 0)=r ∧ jumps x=2*r ∧
      x ((0 : Fin 2).natAdd (p+1) |>.castAdd (q+1))=1
  let B := univ.filter fun v : Word (m+1) =>
    v 0=0 ∧ hammingDist v (fun _ => 0)=r-1 ∧ jumps v+1=r+(r-1)
  have hB : B.card = (m+1-r).choose (r-1) := by
    have h := card_project_run_class m (m+1-(r-1)) (r-1) r (r-1) 0
      (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega))
    change B.card = _ at h
    simpa only [show m+1-(r-1)-1=m+1-r by omega,Nat.choose_self,Nat.mul_one] using h
  have left (x) (hx : P x) : (side x).1 (Fin.last p)=0 := by
    let i : Fin ((p+1)+2+q) := ⟨p,by omega⟩
    have he := isolated_around_ones x hx.2.1 hx.2.2.1 i
    change ¬ ((side x).1 (Fin.last p)=1 ∧
      x ((0 : Fin 2).natAdd (p+1) |>.castAdd (q+1))=1) at he
    have hne : (side x).1 (Fin.last p)≠1 := fun h => he ⟨h,hx.2.2.2⟩
    exact Fin.ext (by have := ((side x).1 (Fin.last p)).isLt; by_contra h; exact hne (Fin.ext (by omega)))
  have recover (x) (hx : P x) : insertTwo (side x) true false=x := by
    let i : Fin ((p+1)+2+q) := ⟨p+1,by omega⟩
    have he := isolated_around_ones x hx.2.1 hx.2.2.1 i
    change ¬ (x ((0 : Fin 2).natAdd (p+1) |>.castAdd (q+1))=1 ∧
      x ((1 : Fin 2).natAdd (p+1) |>.castAdd (q+1))=1) at he
    have hh : x ((1 : Fin 2).natAdd (p+1) |>.castAdd (q+1))=0 := by
      have hne : x ((1 : Fin 2).natAdd (p+1) |>.castAdd (q+1))≠1 :=
        fun h => he ⟨hx.2.2.2,h⟩
      apply Fin.ext
      have hval := (x ((1 : Fin 2).natAdd (p+1) |>.castAdd (q+1))).isLt
      by_contra hn
      exact hne (Fin.ext (by omega))
    have hM : (E.symm x).2.1=twoBits true false := by
      funext i
      fin_cases i
      · exact hx.2.2.2
      · exact hh
    unfold insertTwo
    rw [← hM]
    exact E.apply_symm_apply x
  have hcard : (univ.filter P).card ≤ B.card := by
    refine card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy e => ?_)
    · have hx' := (mem_filter.mp hx).2
      have hrec := recover x hx'
      have hJ := insertTwo_jumps (side x) true false
      change jumps (insertTwo (side x) true false) = jumps (f x)+
        twoDelta (some (isOne ((side x).1 (Fin.last p)))) (some (isOne ((side x).2 0))) true false at hJ
      rw [hrec,hx'.2.2.1,left x hx'] at hJ
      have hδ (b : Bool) : twoDelta (some (isOne 0)) (some b) true false=2 := by cases b <;> decide
      rw [hδ] at hJ
      have hW := hx'.2.1
      have zeroWord : joinThree (fun _ : Fin (p+1) => (0:Fin 2)) (twoBits false false)
          (fun _ : Fin (q+1) => 0) = fun _ => 0 := by
        have e : twoBits false false = fun _ => (0:Fin 2) := by decide
        simp only [e,joinThree,append_zero]
      rw [← hrec,insertTwo,←zeroWord,hamming_joinThree,twoDist] at hW
      change hammingDist (side x).1 (fun _=>0)+hammingDist (side x).2 (fun _=>0)+1 = r at hW
      have hF : hammingDist (f x) (fun _=>0)=r-1 := by
        change hammingDist (Fin.append (side x).1 (side x).2) (fun _=>0)=r-1
        rw [←append_zero (p+1) (q+1),hamming_append]
        omega
      have hZ : f x 0=0 := by
        have h0 := hx'.1
        change (side x).1 0=0 at h0
        change Fin.append (side x).1 (side x).2 0=0
        rw [show (0 : Fin (m+1)) = (0 : Fin (p+1)).castAdd (q+1) from Fin.ext rfl,Fin.append_left]
        exact h0
      exact mem_filter.mpr ⟨mem_univ _,hZ,hF,by omega⟩
    · have E' := congrArg ((appendChoice (p+1) (q+1)).symm) e
      change (appendChoice (p+1) (q+1)).symm ((appendChoice (p+1) (q+1)) (side x)) =
        (appendChoice (p+1) (q+1)).symm ((appendChoice (p+1) (q+1)) (side y)) at E'
      simp only [Equiv.symm_apply_apply] at E'
      rw [← recover x (mem_filter.mp hx).2,← recover y (mem_filter.mp hy).2,E']
  rw [hB] at hcard
  have h : m+1-r = ((p+1)+2+(q+1))-r-2 := by dsimp [m]; omega
  simpa only [P,h] using hcard

private theorem hamming_cast {n m : ℕ} (h : n=m) (x : Word m) :
    hammingDist (fun i : Fin n => x (i.cast h)) (fun _=>0) =
      hammingDist x (fun _=>0) := by
  subst m
  rfl

/-- Every interior coordinate has the same upper bound, including the
last interior coordinate, which is mapped to the first by reversal. -/
theorem isolated_single_site_card {m r : ℕ} (hr : 2 ≤ r) (hn : r+2 ≤ m+1)
    (i : Fin (m+1)) (h0 : 0 < i.val) (hm : i.val < m) :
    (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x=2*r ∧ x i=1).card ≤
      (m+1-r-2).choose (r-1) := by
  have pick (j : Fin (m+1)) (hL : 0 < j.val) (hR : j.val+1 < m) :
      (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x=2*r ∧ x j=1).card ≤
        (m+1-r-2).choose (r-1) := by
    let p := j.val-1
    let q := m-(j.val+2)
    have e : m=p+1+2+q := by dsimp [p,q]; omega
    let E : Word (m+1) ≃ Word ((p+1)+2+(q+1)) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _)
    have hE (x : Word (m+1)) : E x = fun k => x (k.cast (by omega)) := rfl
    have hFirst (x : Word (m+1)) : E x 0=x 0 := rfl
    have hLast (x : Word (m+1)) :
        E x ((0 : Fin 2).natAdd (p+1) |>.castAdd (q+1))=x j := by
      rw [hE]
      apply congrArg x
      exact Fin.ext (by change p+1=j.val; dsimp [p]; omega)
    have hjump (x : Word (m+1)) : jumps (E x)=jumps x := by
      rw [hE]
      exact ThirdDiagonal.jumps_cast _ x
    have hdist (x : Word (m+1)) : hammingDist (E x) (fun _=>0)=hammingDist x (fun _=>0) := by
      rw [hE]
      exact hamming_cast _ x
    have h := isolated_interior_site_card (p:=p) (q:=q) hr (by omega)
    rw [show ((p+1)+2+(q+1))-r-2=m+1-r-2 by omega] at h
    refine le_trans (card_le_card_of_injOn E (fun x hx => ?_) E.injective.injOn) h
    obtain ⟨_,hf,hd,hj,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(hFirst x).trans hf,(hdist x).trans hd,(hjump x).trans hj,(hLast x).trans hh⟩
  by_cases hi : i.val+1 < m
  · exact pick i h0 hi
  have hrev : i.rev.val=1 := by rw [Fin.val_rev]; omega
  have h := pick i.rev (by omega) (by omega)
  refine le_trans (card_le_card_of_injOn (reverseWord (m+1)) (fun x hx => ?_)
    (reverseWord (m+1)).injective.injOn) h
  obtain ⟨_,hf,hd,hj,hs⟩ := mem_filter.mp hx
  have ht := jumps_weight_deficit x
  rw [hd,hj] at ht
  have hz : x (Fin.last m)=0 := by
    generalize he : x (Fin.last m)=v at ht ⊢
    fin_cases v <;> simp at ht ⊢ <;> omega
  have hRevD := low_reversal_distance_const x 0
  exact mem_filter.mpr ⟨mem_univ _,by simpa [reverseWord,Fin.rev_zero] using hz,
    hRevD.trans hd,(low_reversal_jumps x).trans hj,by simpa [reverseWord] using hs⟩

end R5Endpoint.RunCounts.Deletion

-- LowFailure

open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.R5PathEdges _root_.H1Aux.R5Endpoint.RunCounts

namespace R5Endpoint.RunCounts.Deletion

/-- If the unique marked error lies outside the double-change sites, it
can cancel at most one changing edge. -/
theorem hits_le_one_of_no_double {m : ℕ} (x y : Word (m+1))
    (hone : ((leftChanges y∪rightChanges y).filter fun i => x i≠0).card≤1)
    (hd : ∀ i ∈ twoChangeSites y, x i=0) :
    #{i : Fin m | y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ} ≤ 1 := by
  classical
  let hit := univ.filter fun i : Fin m => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ
  let S := (leftChanges y∪rightChanges y).filter fun i => x i≠0
  have witness (i : Fin m) (hi : i∈hit) :
      (i.castSucc∈S ∧ i.castSucc∈rightChanges y) ∨ (i.succ∈S ∧ i.succ∈leftChanges y) := by
    obtain ⟨h,he⟩ := (mem_filter.mp hi).2
    by_cases h0 : x i.castSucc=0
    · have hn : x i.succ≠0 := fun e => he (h0.trans e.symm)
      have hL := (mem_leftChanges y i).mpr h
      exact Or.inr ⟨mem_filter.mpr ⟨mem_union_left _ hL,hn⟩,hL⟩
    · have hR := (mem_rightChanges y i).mpr h
      exact Or.inl ⟨mem_filter.mpr ⟨mem_union_right _ hR,h0⟩,hR⟩
  have hOpp (i j : Fin m)
      (hi : i.castSucc∈S ∧ i.castSucc∈rightChanges y)
      (hj : j.succ∈S ∧ j.succ∈leftChanges y) : False := by
    have e := card_le_one.mp hone _ hi.1 _ hj.1
    have hBoth : i.castSucc∈twoChangeSites y := mem_inter.mpr ⟨e.symm ▸ hj.2,hi.2⟩
    exact (mem_filter.mp hi.1).2 (hd _ hBoth)
  apply card_le_one.mpr
  intro i hi j hj
  rcases witness i hi with hI|hI <;> rcases witness j hj with hJ|hJ
  · exact Fin.castSucc_injective _ (card_le_one.mp hone _ hI.1 _ hJ.1)
  · exact (hOpp i j hI hJ).elim
  · exact (hOpp j i hJ hI).elim
  · exact Fin.succ_injective _ (card_le_one.mp hone _ hI.1 _ hJ.1)

/-- For a low-transition center the only extra way a single marked
error can spoil an isolated word is to hit a double-change site. -/
theorem low_transition_failure {m r : ℕ} (x y : Word (m+1))
    (hJ : 2≤jumps y) (hJx : jumps x=2*r)
    (a b : Fin (m+1)) (ha : a∉leftChanges y∪rightChanges y)
    (hb : b∉leftChanges y∪rightChanges y)
    (hf : jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) :
    2 ≤ (((leftChanges y∪rightChanges y)∪{a,b}).filter fun i => x i≠0).card ∨
      ∃ i ∈ twoChangeSites y, x i≠0 := by
  classical
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let T := S.filter fun i => x i≠0
  let W := (leftChanges y∪rightChanges y).filter fun i => x i≠0
  let hits := univ.filter fun i : Fin m => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ
  have hCost := edge_cost (changeEdges y) y x (fun i => by simp [changeEdges])
  rw [changeEdges_card,hJx] at hCost
  have hhit : (∑ i : Fin m, if i∈changeEdges y ∧ x i.castSucc≠x i.succ then 1 else 0) =
      hits.card := by
    dsimp only [hits]
    rw [card_filter]
    simp only [changeEdges,mem_filter,mem_univ,true_and]
  rw [hhit] at hCost
  have hWT : W⊆T := by
    intro i hi
    exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  change 2 ≤ T.card ∨ _
  by_cases hT : 2≤T.card
  · exact Or.inl hT
  right
  by_contra! hd
  have hW : W.card≤1 := (card_le_card hWT).trans (by omega)
  have hH := hits_le_one_of_no_double x y hW hd
  change hits.card≤1 at hH
  by_cases hz : x a=0 ∧ x b=0
  · rw [if_pos hz] at hf
    omega
  · rw [if_neg hz] at hf
    have oneMore (g : Fin (m+1)) (hg : g∈S) (hg' : g∉leftChanges y∪rightChanges y)
        (hgne : x g≠0) : W.card<T.card :=
      card_lt_card ((ssubset_iff_of_subset hWT).2
        ⟨g,mem_filter.mpr ⟨hg,hgne⟩,fun h => hg' (mem_filter.mp h).1⟩)
    have hzW : W.card=0 := by
      rcases not_and_or.mp hz with h|h
      · have ht := oneMore a (by simp [S]) ha h
        omega
      · have ht := oneMore b (by simp [S]) hb h
        omega
    have zeroHit : hits.card=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hy,hx⟩ := (mem_filter.mp hj).2
      have wEmpty : W=∅ := card_eq_zero.mp hzW
      have noError (i : Fin (m+1)) (hi : i∈leftChanges y∪rightChanges y) : x i=0 := by
        by_contra h
        have H : i∈W := mem_filter.mpr ⟨hi,h⟩
        rw [wEmpty] at H
        simpa using H
      exact hx ((noError _ (mem_union_right _ ((mem_rightChanges y j).mpr hy))).trans
        (noError _ (mem_union_left _ ((mem_leftChanges y j).mpr hy))).symm)
    omega

end R5Endpoint.RunCounts.Deletion

-- LowIsolatedLoss

open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.R5PathEdges _root_.H1Aux.R5Endpoint.RunCounts

namespace R5Endpoint.RunCounts.Deletion

/-- The isolated outer layer loses one Pascal term per double-change
site, plus a fixed-error term for every pair of marked coordinates. -/
private theorem guarded_mark_card {m : ℕ} (y : Word (m+1)) (a b : Fin (m+1)) :
    ((leftChanges y∪rightChanges y)∪{a,b}).card ≤
      LowTransition.markCap (jumps y) (twoChangeSites y).card := by
  have h := card_union_add_card_inter (leftChanges y) (rightChanges y)
  rw [show (leftChanges y).card=jumps y by simp [leftChanges,changeEdges_card],
    show (rightChanges y).card=jumps y by simp [rightChanges,changeEdges_card]] at h
  change (leftChanges y∪rightChanges y).card + (twoChangeSites y).card = _ at h
  have hb := card_union_le (leftChanges y∪rightChanges y) ({a,b} : Finset (Fin (m+1)))
  have hp := card_insert_le a ({b} : Finset (Fin (m+1)))
  rw [card_singleton] at hp
  unfold LowTransition.markCap
  omega

private theorem double_card_bound {m : ℕ} (y : Word (m+1)) (hJ : 2≤jumps y) :
    (twoChangeSites y).card ≤ jumps y-1 := by
  have h := component_parameters y (by omega)
  dsimp only at h
  omega

theorem low_transition_isolated_loss {m r : ℕ} (hr : 2≤r) (hn : r+2≤ m+1)
    (y : Word (m+1)) (hJ : 2≤jumps y)
    (a b : Fin (m+1)) (ha : a∉leftChanges y∪rightChanges y)
    (hb : b∉leftChanges y∪rightChanges y) :
    (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x=2*r ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1).card ≤
      (twoChangeSites y).card*(m+1-r-2).choose (r-1) +
        (LowTransition.markCap (jumps y) (twoChangeSites y).card).choose 2*(m+1-2).choose (r-2) := by
  classical
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let D := twoChangeSites y
  let A (i : Fin (m+1)) := univ.filter fun x : Word (m+1) =>
    x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x=2*r ∧ x i=1
  let B (P : Finset (Fin (m+1))) := pinned r P
  have hA (i : Fin (m+1)) (hi : i∈D) : (A i).card≤(m+1-r-2).choose (r-1) := by
    obtain ⟨hl,hr'⟩ := mem_inter.mp hi
    have hL : i.val≠0 := fun h => zero_not_leftChanges y ((Fin.ext h : i=0) ▸ hl)
    have hR : i.val≠m := fun h => last_not_rightChanges y ((Fin.ext h : i=Fin.last m) ▸ hr')
    exact isolated_single_site_card hr hn i (by omega) (by have := i.isLt; omega)
  have hB (P : Finset (Fin (m+1))) (hp : P∈S.powersetCard 2) :
      (B P).card≤(m+1-2).choose (r-2) := by
    have hh := pinned_card (w:=r) P
    rw [(mem_powersetCard.mp hp).2,if_pos hr] at hh
    exact hh
  have hS := guarded_mark_card y a b
  have inc : (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x=2*r ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) ⊆
        D.biUnion A ∪ (S.powersetCard 2).biUnion B := by
    intro x hx
    obtain ⟨_,h0,hW,hJx,hf⟩ := mem_filter.mp hx
    rcases low_transition_failure x y hJ hJx a b ha hb hf with hm | ⟨i,hi,hix⟩
    · obtain ⟨P,hSub,hP⟩ := exists_subset_card_eq hm
      have hPS : P⊆S := hSub.trans (filter_subset _ _)
      apply mem_union_right _
      exact mem_biUnion.mpr ⟨P,mem_powersetCard.mpr ⟨hPS,hP⟩,
        mem_filter.mpr ⟨mem_univ _,hW,fun i hi => (mem_filter.mp (hSub hi)).2⟩⟩
    · have hi1 : x i=1 := Fin.ext (by have := (x i).isLt; have h : (x i).val≠0 := fun h => hix (Fin.ext h); omega)
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h0,hW,hJx,hi1⟩⟩)
  have hLeft := card_biUnion_le_card_mul D A _ hA
  have hPc : (S.powersetCard 2).card≤(LowTransition.markCap (jumps y) D.card).choose 2 := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 hS
  have hRight := (card_biUnion_le_card_mul (S.powersetCard 2) B _ hB).trans (Nat.mul_le_mul_right _ hPc)
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add hLeft hRight))

end R5Endpoint.RunCounts.Deletion

-- LowAdjacent

open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.R5PathEdges _root_.H1Aux.R5Endpoint.RunCounts

namespace R5Endpoint.RunCounts.Deletion
private theorem adjacent_pair_of_one_short {m r : ℕ} (x : Word (m+1))
    (hW : hammingDist x (fun _=>0)=r) (hJ : jumps x+2=2*r) (h0 : x 0=0) :
    ∃ i : Fin m, x i.castSucc=1 ∧ x i.succ=1 := by
  have h := jumps_weight_deficit x
  rw [hW,h0] at h
  norm_num at h
  have hl : (if x (Fin.last m)=1 then 1 else 0 : ℕ)≤1 := by split <;> omega
  have ha : adjacentOnes x=1 := by omega
  by_contra! hf
  have he : adjacentOnes x=0 := by
    unfold adjacentOnes
    exact sum_eq_zero (fun i _ => if_neg (fun h => hf i h.1 h.2))
  omega

/-- A marked error either lies in the adjacent error pair, which fixes
one of two incident pairs, or fixes a third coordinate. -/
theorem adjacent_layer_one_mark {m r : ℕ} (i : Fin (m+1)) (hr : 2≤r) :
    (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x+2=2*r ∧ x i≠0).card ≤
      2*(m+1-2).choose (r-2)+(if 3≤r then m*(m+1-3).choose (r-3) else 0) := by
  classical
  let edges := (univ : Finset (Fin m))
  let near := edges.filter fun j => j.castSucc=i ∨ j.succ=i
  let far := edges \ near
  let P (j : Fin m) : Finset (Fin (m+1)) := {j.castSucc,j.succ}
  let nearFam (j : Fin m) := pinned r (P j)
  let farFam (j : Fin m) := pinned r (insert i (P j))
  have hp (j : Fin m) : (P j).card=2 := by
    apply card_pair
    intro e
    have h := congrArg Fin.val e
    change j.val=j.val+1 at h
    omega
  have hNear : near.card≤2 := by
    let A := edges.filter fun j => j.castSucc=i
    let B := edges.filter fun j => j.succ=i
    have he : near=A∪B := by ext; simp [near,A,B,edges]
    have hA : A.card≤1 := card_le_one.mpr (fun j hj k hk =>
      Fin.castSucc_injective _ (((mem_filter.mp hj).2).trans ((mem_filter.mp hk).2).symm))
    have hB : B.card≤1 := card_le_one.mpr (fun j hj k hk =>
      Fin.succ_injective _ (((mem_filter.mp hj).2).trans ((mem_filter.mp hk).2).symm))
    rw [he]
    exact (card_union_le _ _).trans (Nat.add_le_add hA hB)
  have hPc (j : Fin m) (hj : j∈far) : (insert i (P j)).card=3 := by
    have hn := (mem_sdiff.mp hj).2
    have hne : i∉P j := by
      intro hi
      apply hn
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hi with h | h
      · exact Or.inl h.symm
      · exact Or.inr (mem_singleton.mp h).symm
    rw [card_insert_of_notMem hne,hp]
  have hInc : (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x+2=2*r ∧ x i≠0) ⊆
      near.biUnion nearFam ∪ far.biUnion farFam := by
    intro x hx
    obtain ⟨_,h0,hW,hJ,hi⟩ := mem_filter.mp hx
    obtain ⟨j,hj⟩ := adjacent_pair_of_one_short x hW hJ h0
    have hMem (k : Fin (m+1)) (hk : k∈P j) : x k≠0 := by
      rcases mem_insert.mp hk with rfl|hh
      · rw [hj.1]; decide
      · rw [mem_singleton.mp hh,hj.2]; decide
    by_cases hn : j∈near
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,hn,mem_filter.mpr ⟨mem_univ _,hW,hMem⟩⟩)
    · apply mem_union_right _
      refine mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hn⟩,mem_filter.mpr ⟨mem_univ _,hW,?_⟩⟩
      intro k hk
      rcases mem_insert.mp hk with rfl|he
      · exact hi
      · exact hMem k he
  have hNc : (near.biUnion nearFam).card≤2*(m+1-2).choose (r-2) := by
    refine (card_biUnion_le_card_mul _ _ _ (fun j _ => ?_)).trans
      (Nat.mul_le_mul_right _ hNear)
    have h := pinned_card (w:=r) (P j)
    rwa [hp,if_pos hr] at h
  have hFc : (far.biUnion farFam).card≤(if 3≤r then m*(m+1-3).choose (r-3) else 0) := by
    have hF : far.card≤ m := (card_le_card (sdiff_subset : far⊆edges)).trans_eq (by simp [edges])
    have h := card_biUnion_le_card_mul far farFam (if 3≤r then (m+1-3).choose (r-3) else 0)
      (fun j hj => by simpa only [farFam,hPc j hj] using pinned_card (w:=r) (insert i (P j)))
    refine h.trans ((Nat.mul_le_mul_right _ hF).trans ?_)
    split <;> simp_all
  exact (card_le_card hInc).trans ((card_union_le _ _).trans (Nat.add_le_add hNc hFc))

end R5Endpoint.RunCounts.Deletion

-- LowLayerEstimates

namespace R5Endpoint.RunCounts.Deletion

theorem adjacent_mark_choose_bound {N r : ℕ} (hN : 2*r≤N) (hr : 2≤r) :
    2*(N-2).choose (r-2)+(if 3≤r then (N-1)*(N-3).choose (r-3) else 0)
      ≤ 2*r*(N-2).choose (r-2) := by
  by_cases h : 3≤r
  · rw [if_pos h]
    have he := Nat.add_one_mul_choose_eq (N-3) (r-3)
    rw [show N-3+1=N-2 by omega,show r-3+1=r-2 by omega] at he
    have hM : (N-1)*(N-3).choose (r-3) ≤ 2*(r-2)*(N-2).choose (r-2) := by
      calc
        _ ≤ (2*(N-2))*(N-3).choose (r-3) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2*((N-2)*(N-3).choose (r-3)) := by ring
        _ = _ := by rw [he]; ring
    have hCoeff := Nat.mul_le_mul_right ((N-2).choose (r-2)) (show 2+2*(r-2)≤2*r by omega)
    rw [Nat.add_mul] at hCoeff
    omega
  · rw [if_neg h,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (by omega)

theorem inner_mark_choose_bound {N r : ℕ} (hN : 2*r≤N) (hr : 2≤r) :
    (N-1).choose (r-2) ≤ 2*(N-2).choose (r-2) := by
  let k := r-2
  let C := N-1-k
  have hC : 0<C := by dsimp [C,k]; omega
  have he := Nat.choose_mul_succ_eq (N-2) k
  rw [show N-2+1=N-1 by omega] at he
  change (N-2).choose k*(N-1) = (N-1).choose k*C at he
  apply Nat.le_of_mul_le_mul_right (c:=C) _ hC
  calc
    _ = (N-2).choose k*(N-1) := he.symm
    _ ≤ (N-2).choose k*(2*C) := Nat.mul_le_mul_left _ (by dsimp [C,k]; omega)
    _ = _ := by ring

end R5Endpoint.RunCounts.Deletion

-- LowShell

open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.R5PathEdges _root_.H1Aux.R5Endpoint.RunCounts

namespace R5Endpoint.RunCounts.Deletion

private theorem unmarked_layer {N : ℕ} (Q : Finset (Word N))
    (S : Finset (Fin N)) (cap : ℕ)
    (hcap : ∀ i ∈ S, (Q.filter fun x => x i≠0).card≤cap) :
    Q.card ≤ (Q.filter fun x => ∀ i ∈ S, x i=0).card + S.card*cap := by
  classical
  let good := Q.filter fun x => ∀ i ∈ S, x i=0
  let bad := Q.filter fun x => ¬ ∀ i ∈ S, x i=0
  let F (i : Fin N) := Q.filter fun x => x i≠0
  have hb : bad ⊆ S.biUnion F := by
    intro x hx
    obtain ⟨hq,he⟩ := mem_filter.mp hx
    push Not at he
    obtain ⟨i,hi,hne⟩ := he
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hq,hne⟩⟩
  have hC := (card_le_card hb).trans (card_biUnion_le_card_mul S F cap hcap)
  have hBoth : good.card+bad.card=Q.card := card_filter_add_card_filter_not _
  change Q.card≤good.card+_
  omega

private theorem add_unmarked_jumps {m : ℕ} (y x : Word (m+1))
    (hx : ∀ i ∈ leftChanges y∪rightChanges y, x i=0) :
    jumps (fun i => x i+y i)=jumps x+jumps y := by
  have h := edge_cost (changeEdges y) y x (fun i => by simp [changeEdges])
  rw [changeEdges_card] at h
  have hzero (i : Fin m) (hi : i ∈ (univ : Finset (Fin m))) :
      (if i∈changeEdges y ∧ x i.castSucc≠x i.succ then 1 else 0 : ℕ)=0 := by
    by_cases he : i∈changeEdges y
    · have ha := hx i.castSucc (mem_union_right _ (mem_map.mpr ⟨i,he,rfl⟩))
      have hb := hx i.succ (mem_union_left _ (mem_map.mpr ⟨i,he,rfl⟩))
      simp [ha,hb]
    · simp [he]
  rw [sum_eq_zero hzero,Nat.mul_zero,Nat.add_zero] at h
  exact h

/-- Exact residual shell comparison for centers with two or three jumps
and two protected coordinates. -/
theorem low_guarded_shell {m r : ℕ} (y : Word (m+1))
    (hr : 2 ≤ r) (hJ : 2 ≤ jumps y) (hJ' : jumps y ≤ 3)
    (a b : Fin (m+1)) (za : y a=0) (zb : y b=0)
    (ha : a∉leftChanges y∪rightChanges y) (hb : b∉leftChanges y∪rightChanges y)
    (hN : (r=2 ∧ LowTransition.gapTwo (jumps y)+4 ≤ m+1) ∨
      (3≤r ∧ r+2+2*LowTransition.gapRate (jumps y)*r+2*r*r ≤ m+1)) :
    (m+1-r-2).choose r ≤ (univ.filter fun x : Word (m+1) =>
      hammingDist x y ≤ r ∧ 2*r+1 < jumps x + (if x a=0 ∧ x b=0 then 2 else 0)).card := by
  classical
  have hLen : 2*r+2 ≤ m+1 := by
    rcases hN with ⟨h,h'⟩|⟨h,h'⟩
    · by_cases hj : jumps y=2 <;> simp [LowTransition.gapTwo,hj] at h' <;> omega
    · by_cases hj : jumps y=2 <;> simp [LowTransition.gapRate,hj] at h' <;> omega
  let C := (m+1-r-2).choose r
  let P := (m+1-r-2).choose (r-1)
  let K := (m+1-2).choose (r-2)
  let W (x : Word (m+1)) := hammingDist x (fun _=>0)
  let bonus (x : Word (m+1)) : ℕ := if x a=0 ∧ x b=0 then 2 else 0
  let E : Word (m+1) ≃ Word (m+1) :=
    ⟨fun e i=>e i+y i, fun x i=>x i-y i,
      by intro x; funext i; simp, by intro x; funext i; simp⟩
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let D := (twoChangeSites y).card
  let M := LowTransition.markCap (jumps y) D
  have hD : D≤jumps y-1 := double_card_bound y hJ
  let Q := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x=2*r
  let A := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x+2=2*r
  let I := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r-1 ∧ jumps x+2=2*r
  let good (x : Word (m+1)) : Prop := 2*r+1 < jumps (E x)+bonus (E x)
  let clean (x : Word (m+1)) : Prop := ∀ i∈S, x i=0
  let G := Q.filter good
  let U := A.filter clean
  let V := I.filter clean
  have hP := Nat.choose_le_choose (r-1) (show m+1-r-2 ≤ m+1-r-1 by omega)
  have hQ : Q.card=C+P := by
    have hx := card_project_run_class m (m+1-r) r (r+1) r 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
    have hsets : Q = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=(r+1)+r) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx]
    simp only [Nat.add_sub_cancel,Nat.choose_self,Nat.mul_one,C,P]
    have he := Nat.choose_succ_succ (m+1-r-2) (r-1)
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,show m+1-r-2+1=m+1-r-1 by omega,
      show r-1+1=r by omega] at he
    exact he.trans (Nat.add_comm _ _)
  have hA : (r-1)*P≤A.card := by
    have hx := card_project_run_class m (m+1-r) r r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : A = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [A,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,show r-1-1=r-2 by omega,
      show (r-1).choose (r-2)=r-1 by
        simpa only [show r-2+1=r-1 by omega] using Nat.choose_succ_self_right (r-2)]
    rw [Nat.mul_comm (r-1) P]
    exact Nat.mul_le_mul_right (r-1) hP
  have hI : P≤I.card := by
    have hx := card_project_run_class m (m+1-(r-1)) (r-1) r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : I = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r-1 ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [I,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,Nat.choose_self,Nat.mul_one]
    exact Nat.choose_le_choose _ (by omega)
  have hS : S.card ≤ M := guarded_mark_card y a b
  have hOuter : C+P≤G.card+D*P+M.choose 2*K := by
    have hLoss := low_transition_isolated_loss hr (by omega) y hJ a b ha hb
    have ht := card_filter_add_card_filter_not (s:=Q) good
    change G.card + (Q.filter fun x => ¬good x).card = Q.card at ht
    have he : (Q.filter fun x => ¬good x) =
      univ.filter (fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x=2*r ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and,good,E,Equiv.coe_fn_mk,bonus,za,zb,add_zero,not_lt]
      tauto
    rw [he,hQ] at ht
    dsimp only [W] at ht
    change _ ≤ D*P+M.choose 2*K at hLoss
    omega
  have hAdjacent (i : Fin (m+1)) :
      (A.filter fun x => x i≠0).card ≤ 2*K+(if 3≤r then m*(m+1-3).choose (r-3) else 0) := by
    simpa only [A,filter_filter,and_assoc,W,K] using adjacent_layer_one_mark i hr
  have hInner (i : Fin (m+1)) : (I.filter fun x => x i≠0).card≤(m+1-1).choose (r-2) := by
    have hpin := pinned_card (w:=r-1) ({i} : Finset (Fin (m+1)))
    rw [card_singleton,if_pos (show 1≤r-1 by omega),show r-1-1=r-2 by omega] at hpin
    refine (card_le_card ?_).trans hpin
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2.1,
      fun j hj => mem_singleton.mp hj ▸ hi⟩
  have hPay : C≤G.card+U.card+V.card := by
    rcases hN with ⟨rfl,hn⟩|⟨hr3,hn⟩
    · have ha' := unmarked_layer A S 2 (fun i _ => by
        have hi := hAdjacent i
        simpa [K] using hi)
      have hi' := unmarked_layer I S 1 (fun i _ => by simpa using hInner i)
      change A.card≤U.card+S.card*2 at ha'
      change I.card≤V.card+S.card*1 at hi'
      have hC := Nat.mul_le_mul_right 2 hS
      have hOuter' : C+P≤G.card+D*P+M.choose 2 := by simpa [K] using hOuter
      have hA' : P≤A.card := by simpa using hA
      have hBudget : LowTransition.gapTwo (jumps y)≤P := by
        simp [P,Nat.choose_one_right]
        omega
      have hCost : M.choose 2+3*M ≤ (3-D)*P := by
        calc
          _ ≤ LowTransition.gapTwo (jumps y)*(3-D) :=
            LowTransition.mark_coeff_two hJ hJ' hD
          _ = (3-D)*LowTransition.gapTwo (jumps y) := Nat.mul_comm _ _
          _ ≤ _ := Nat.mul_le_mul_left _ hBudget
      exact LowTransition.paid_layers_two D C P M G.card U.card V.card (by omega)
        hOuter' (by omega) (by omega) hCost
    · have ha' := unmarked_layer A S (2*r*K) (fun i _ => (hAdjacent i).trans (by
        simpa only [K,show m+1-1=m by omega] using
          adjacent_mark_choose_bound (N:=m+1) (r:=r) (by omega) hr))
      have hi' := unmarked_layer I S (2*K) (fun i _ => (hInner i).trans
        (inner_mark_choose_bound (N:=m+1) (r:=r) (by omega) hr))
      change A.card≤U.card+S.card*(2*r*K) at ha'
      change I.card≤V.card+S.card*(2*K) at hi'
      have hC := Nat.mul_le_mul_right (2*r*K) hS
      have hI' := Nat.mul_le_mul_right (2*K) hS
      rw [show M*(2*r*K)=2*r*M*K by ring] at hC
      rw [show M*(2*K)=2*M*K by ring] at hI'
      have hShift := choose_shift_le_twice (B:=m+1-r-2) (q:=r) (r:=r) (k:=r-2)
        (by omega) le_rfl (by omega)
      rw [show m+1-r-2+r=m+1-2 by omega] at hShift
      have hBudget : LowTransition.gapRate (jumps y)*K≤P :=
        LowTransition.choose_gap_with_rate hr3 hn hShift
      have hCost : (M.choose 2+2*r*M+2*M)*K ≤ (r+1-D)*P := by
        calc
          _ ≤ (LowTransition.gapRate (jumps y)*(r+1-D))*K :=
            Nat.mul_le_mul_right _ (LowTransition.mark_coeff hJ hJ' hD hr3)
          _ = (r+1-D)*(LowTransition.gapRate (jumps y)*K) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hBudget
      exact LowTransition.paid_layers r D C P K M G.card U.card V.card hr (by omega)
        hOuter (by omega) (by omega) hCost
  have hGU : Disjoint G U := by
    apply disjoint_left.mpr
    intro x hg hu
    have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.2
    have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.2
    omega
  have hGUV : Disjoint (G∪U) V := by
    apply disjoint_left.mpr
    intro x hgu hv
    have hv' := (mem_filter.mp (mem_filter.mp hv).1).2.2.1
    rcases mem_union.mp hgu with hg|hu
    · have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.1
      omega
    · have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.1
      omega
  have ht (x : Word (m+1)) (hx : clean x) (hj : jumps x+2=2*r) : good x := by
    have hmain := add_unmarked_jumps y x (fun i hi => hx i (mem_union_left _ hi))
    have hxa : x a=0 := hx a (by simp [S])
    have hxb : x b=0 := hx b (by simp [S])
    change 2*r+1 < jumps (E x)+bonus (E x)
    change jumps (E x)=_ at hmain
    have ha' : E x a=0 := by simp [E,hxa,za]
    have hb' : E x b=0 := by simp [E,hxb,zb]
    simp only [bonus,ha',hb',true_and,if_true]
    omega
  rw [←card_union_of_disjoint hGU,←card_union_of_disjoint hGUV] at hPay
  apply hPay.trans
  refine card_le_card_of_injOn E (fun x hx => ?_) E.injective.injOn
  have h : W x≤r ∧ good x := by
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hg|hu
      · have hg' := mem_filter.mp hg
        exact ⟨(mem_filter.mp hg'.1).2.2.1.le,hg'.2⟩
      · have hu' := mem_filter.mp hu
        obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hu'.1
        exact ⟨hw.le,ht x hu'.2 hj⟩
    · have hv := mem_filter.mp hx
      obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hv.1
      exact ⟨by rw [hw]; omega,ht x hv.2 hj⟩
  have he := hammingDist_comp (x:=x) (y:=fun _ => (0:Fin 2))
    (fun i b => b+y i) (fun _ _ _ h => add_right_cancel h)
  have hdist : hammingDist (E x) y = W x := by
    simpa only [E,Equiv.coe_fn_mk,W,zero_add] using he
  exact mem_filter.mpr ⟨mem_univ _,hdist ▸ h.1,h.2⟩

end R5Endpoint.RunCounts.Deletion

namespace R5Endpoint.RunCounts.Deletion
open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint.RunCounts

private def lowGuardedLength (n r J : ℕ) : Prop :=
  (r=2 ∧ LowTransition.gapTwo J+6 ≤ n) ∨
    (3≤r ∧ r+4+2*LowTransition.gapRate J*r+2*r*r ≤ n)

private theorem low_guarded_long_interior {p q d : ℕ} (y : Sides p q)
    (hd : 4 ≤ d) (hJ : 2 ≤ jumps (glue y)) (hJ' : jumps (glue y) ≤ 3)
    (hN : lowGuardedLength ((p+1)+(q+1)+2) (d-2) (jumps (glue y)))
    (za : y.1 (Fin.last p)=0) (zb : y.2 0=0)
    (ha : (Fin.last p).castAdd (q+1) ∉ leftChanges (m:=p+1+q) (glue y)∪rightChanges (m:=p+1+q) (glue y))
    (hb : (0 : Fin (q+1)).natAdd (p+1) ∉ leftChanges (m:=p+1+q) (glue y)∪rightChanges (m:=p+1+q) (glue y)) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hRoom : d≤(p+1)+(q+1) := by
    rcases hN with ⟨h,h'⟩|⟨h,h'⟩
    · by_cases hj : jumps (glue y)=2 <;> simp [LowTransition.gapTwo,hj] at h' <;> omega
    · omega
  let E : Sides p q ≃ Word ((p+1)+(q+1)) := appendChoice (p+1) (q+1)
  let a := (Fin.last p).castAdd (q+1)
  let b := (0 : Fin (q+1)).natAdd (p+1)
  have hza : glue y a=0 := by simpa [glue,a] using za
  have hzb : glue y b=0 := by simpa [glue,b] using zb
  have h := low_guarded_shell (m:=p+1+q) (r:=d-2) (glue y)
    (by omega) hJ hJ' a b hza hzb ha hb (by
      rcases hN with ⟨h,h'⟩|⟨h,h'⟩
      · exact Or.inl ⟨h,by omega⟩
      · exact Or.inr ⟨h,by omega⟩)
  rw [show p+1+q+1-(d-2)-2=((p+1)+(q+1))-d by omega] at h
  have hR : (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
    apply h.trans
    rw [card_filter]
    let counted (i : Word ((p+1)+(q+1))) : ℕ :=
      if hammingDist i (glue y)≤d-2 ∧ 2*(d-2)+1<jumps i+(if i a=0 ∧ i b=0 then 2 else 0)
      then 1 else 0
    change (∑ i, counted i) ≤ _
    rw [← E.sum_comp counted]
    unfold interiorResidual
    apply sum_le_sum
    intro x _
    change (if hammingDist (glue x) (glue y)≤d-2 ∧
        2*(d-2)+1<jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
      then 1 else 0) ≤ _
    by_cases hx : hammingDist (glue x) (glue y)≤d-2 ∧
        2*(d-2)+1<jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
    · rw [if_pos hx]
      have hhpost := hx.2
      simp only [a,b,glue,Fin.append_left,Fin.append_right] at hhpost
      have score := seam_score (x.1 (Fin.last p)) (x.2 0) (jumps (glue x))
        (hammingDist (glue x) (glue y)) (d-2) hx.1 hhpost
      rw [show 2*(d-2)+1=2*d-3 by omega,show d-2+2=d by omega] at score
      exact score.trans (Nat.le_add_right _ _)
    · rw [if_neg hx]
      exact Nat.zero_le _
  exact interior_comparison_of_residual y (by omega) hRoom hR

end R5Endpoint.RunCounts.Deletion

namespace ThirdDiagonal
open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.RunCounts _root_.H1Aux.R5Endpoint.RunCounts.Deletion _root_.H1Aux.R5Endpoint.InteriorTransfer

/-- The witnesses delete the first and both entries of a specified equal pair. -/
private def ExactDiagonalStep {n : ℕ} (d : ℕ) (y : Word n) : Prop :=
    ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j ∧
    ∃ u : Word (n-1), ∃ v : Word (n-2),
      (∀ a : Fin (n-1), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 1) ∧ u a = y b) ∧
      (∀ a : Fin (n-2), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 2) ∧ v a = y b) ∧
      outsideBall (n-1) (2*d-3) d u + outsideBall (n-2) (2*(d-1)-3) (d-1) v +
        outsideBall n (2*d-3) d (fun _=>1) ≤
      outsideBall n (2*d-3) d y + outsideBall (n-1) (2*d-3) d (fun _=>1) +
        outsideBall (n-2) (2*(d-1)-3) (d-1) (fun _=>1)

private theorem exact_step_cast {n n' d : ℕ} (h : n=n') (y : Word n)
    (hs : ExactDiagonalStep d (fun i : Fin n' => y (i.cast h.symm))) :
    ExactDiagonalStep d y := by
  subst n'
  exact hs

private theorem cutWord_spec {n m : ℕ} (y : Word n) (i : Fin n) (t : ℕ) (hn : m+t=n)
    (a : Fin m) :
    ∃ b : Fin n, b.val = a.val + (if a.val < i.val then 0 else t) ∧
      cutWord y i.val t hn a = y b := by
  refine ⟨⟨a.val + (if a.val < i.val then 0 else t),?_⟩,rfl,rfl⟩
  have := a.isLt
  split <;> omega

private theorem exact_from_cut {n d a b : ℕ} (y : Word n) (i j : Fin n)
    (hij : j.val=i.val+1) (he : y i=y j) (ha : a+1=n) (hb : b+2=n)
    (h : outsideBall a (2*d-3) d (cutWord y i.val 1 ha) +
      outsideBall b (2*(d-1)-3) (d-1) (cutWord y i.val 2 hb) +
      outsideBall n (2*d-3) d (fun _=>1) ≤
      outsideBall n (2*d-3) d y + outsideBall a (2*d-3) d (fun _=>1) +
      outsideBall b (2*(d-1)-3) (d-1) (fun _=>1)) : ExactDiagonalStep d y := by
  obtain rfl : a=n-1 := by omega
  obtain rfl : b=n-2 := by omega
  exact ⟨i,j,hij,he,cutWord y i.val 1 ha,cutWord y i.val 2 hb,
    cutWord_spec y i 1 ha,cutWord_spec y i 2 hb,h⟩

theorem r5_h1_exact_low_guarded {n d : ℕ} (y : Word n) (hd : 4 ≤ d)
    (hJ : 2 ≤ jumps y) (hJ' : jumps y ≤ 3)
    (hN : lowGuardedLength n (d-2) (jumps y)) : ExactDiagonalStep d y := by
  have hLong : 5*(jumps y+1)< n := by
    rcases hN with ⟨h,h'⟩|⟨h,h'⟩
    · by_cases hj : jumps y=2 <;> simp [LowTransition.gapTwo,hj] at h' <;> omega
    · by_cases hj : jumps y=2 <;> simp [LowTransition.gapRate,hj] at h' <;> omega
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨a,hA,hs⟩ := six_equal_of_long y hLong
  let p := a+1
  let q := m-(a+4)
  have hq : 1≤q := by dsimp [q]; omega
  have hn : m+1=(p+1)+2+(q+1) := by dsimp [p,q]; omega
  let z : Word ((p+1)+2+(q+1)) := fun i => y (i.cast hn.symm)
  have eq (t : Fin 5) :
      z ⟨a+t.val,by have := t.isLt; omega⟩ = z ⟨a+t.val+1,by have := t.isLt; omega⟩ := hs t
  have h0 := eq ⟨0,by decide⟩
  have h1 := eq ⟨1,by decide⟩
  have h2 := eq ⟨2,by decide⟩
  have h3 := eq ⟨3,by decide⟩
  have h4 := eq ⟨4,by decide⟩
  have hp : z ⟨p+1,by omega⟩=z ⟨p+2,by omega⟩ := h2
  apply exact_step_cast hn y
  refine exact_from_cut (a:=(p+1)+1+(q+1)) (b:=(p+1)+(q+1))
    z ⟨p+1,by omega⟩ ⟨p+2,by omega⟩ rfl hp (by omega) (by omega) ?_
  apply extend_pair (k:=2*d-3) (k':=2*(d-1)-3) (d:=d) z hp
  intro sides hGlue
  let v : Word ((p+1)+(q+1)) := cutWord z (p+1) 2 (by omega)
  have hv := FlatPairSelection.trim_count z hp
  have hflat : z ⟨p,by omega⟩=z ⟨p+1,by omega⟩ := h1
  have htrim : jumps z = jumps v := by
    change jumps z = jumps v + _ at hv
    simpa only [hflat,ne_eq,not_true_eq_false,false_and,if_false,Nat.add_zero] using hv
  have hZ : jumps z=jumps y := jumps_cast hn.symm y
  have further : jumps (glue sides)=jumps y := by
    rw [←hZ,htrim,funext hGlue]
    unfold jumps
    have preserve (b c t : Fin 2) : b+t≠c+t ↔ b≠c := by simp
    simp only [preserve]
    rfl
  let cut₀ : Fin (p+1+q) := ⟨a,by omega⟩
  let cut₁ : Fin (p+1+q) := ⟨a+1,by omega⟩
  let cut₂ : Fin (p+1+q) := ⟨a+2,by omega⟩
  have same (i : Fin ((p+1)+(q+1))) (hi : a ≤ i.val) (hj : i.val≤a+3) : glue sides i=0 := by
    rw [hGlue]
    have he : cutWord z (p+1) 2 (by omega) i=z ⟨a+2,by omega⟩ := by
      have choices : i.val=a ∨ i.val=a+1 ∨ i.val=a+2 ∨ i.val=a+3 := by omega
      rcases choices with hh|hh|hh|hh
      · have h : i=⟨a,by omega⟩ := Fin.ext hh
        rw [h]
        simpa [cutWord,p,show a<a+1+1 by omega] using h0.trans h1
      · have h : i=⟨a+1,by omega⟩ := Fin.ext hh
        rw [h]
        simpa [cutWord,p,show a+1<a+1+1 by omega] using h1
      · have h : i=⟨a+2,by omega⟩ := Fin.ext hh
        rw [h]
        have hde : z ⟨a+4,by omega⟩=z ⟨a+2,by omega⟩ := h3.symm.trans h2.symm
        simpa [cutWord,p] using hde
      · have h : i=⟨a+3,by omega⟩ := Fin.ext hh
        rw [h]
        have hde : z ⟨a+5,by omega⟩=z ⟨a+2,by omega⟩ := h4.symm.trans (h3.symm.trans h2.symm)
        simpa [cutWord,p,Nat.add_assoc] using hde
    rw [he]
    have h (b : Fin 2) : b+b=0 := by fin_cases b <;> decide
    exact h _
  have leftEq : (Fin.last p).castAdd (q+1)=cut₀.succ := Fin.ext rfl
  have rightEq : (0 : Fin (q+1)).natAdd (p+1)=cut₁.succ := Fin.ext rfl
  have zL : glue sides cut₀.succ=0 := same _ (by change a ≤ a+1; omega) (by change a+1 ≤ a+3; omega)
  have zR : glue sides cut₁.succ=0 := same _ (by change a ≤ a+2; omega) (by change a+2 ≤ a+3; omega)
  have q0 : glue sides cut₀.castSucc=0 := same _ (by change a ≤ a; omega) (by change a ≤ a+3; omega)
  have q1 : glue sides cut₁.castSucc=0 := zL
  have q2 : glue sides cut₂.castSucc=0 := zR
  have q3 : glue sides cut₂.succ=0 := same _ (by change a ≤ a+3; omega) (by change a+3 ≤ a+3; omega)
  apply low_guarded_long_interior sides hd (further.symm ▸ hJ) (further.symm ▸ hJ') (by
    have he : (p+1)+(q+1)+2=m+1 := by omega
    simpa only [he,further] using hN)
  · simpa only [←leftEq, glue, Fin.append_left] using zL
  · simpa only [←rightEq, glue, Fin.append_right] using zR
  · rw [leftEq]
    exact flat_guard _ cut₀ cut₁ rfl (q0.trans zL.symm) (q1.trans zR.symm)
  · rw [rightEq]
    exact flat_guard _ cut₁ cut₂ rfl (q1.trans zR.symm) (q2.trans q3.symm)

end ThirdDiagonal

open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint _root_.H1Aux.R5Endpoint.RunCounts
open _root_.H1Aux.R5Endpoint.R5PathEdges _root_.H1Aux.R5Endpoint.RunCounts.Deletion
namespace R5Endpoint.RunCounts.Deletion
theorem tight_low_transition_isolated_loss {m r : ℕ} (hr : 2 ≤ r) (hn : r+2 ≤ m+1)
    (y : Word (m+1)) (hJ : 2 ≤ jumps y)
    (a b : Fin (m+1)) (ha : a∉leftChanges y∪rightChanges y)
    (hb : b∉leftChanges y∪rightChanges y) :
    (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x=2*r ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1).card ≤
      (twoChangeSites y).card*(m+1-r-2).choose (r-1) +
        (2*jumps y+2-2*(twoChangeSites y).card).choose 2*(m+1-2).choose (r-2) := by
  classical
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let D := twoChangeSites y
  let T := S \ D
  let A (i : Fin (m+1)) := univ.filter fun x : Word (m+1) =>
    x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x=2*r ∧ x i=1
  let B (P : Finset (Fin (m+1))) := pinned r P
  have hA (i : Fin (m+1)) (hi : i∈D) : (A i).card≤(m+1-r-2).choose (r-1) := by
    obtain ⟨hl,hr'⟩ := mem_inter.mp hi
    have hL : i.val≠0 := fun h => zero_not_leftChanges y ((Fin.ext h : i=0) ▸ hl)
    have hR : i.val≠m := fun h => last_not_rightChanges y ((Fin.ext h : i=Fin.last m) ▸ hr')
    exact isolated_single_site_card hr hn i (by omega) (by have := i.isLt; omega)
  have hB (P : Finset (Fin (m+1))) (hp : P∈T.powersetCard 2) :
      (B P).card≤(m+1-2).choose (r-2) := by
    have hh := pinned_card (w:=r) P
    rw [(mem_powersetCard.mp hp).2,if_pos hr] at hh
    exact hh
  have hDS : D ⊆ S := by
    intro i hi
    exact mem_union_left _ (mem_union_left _ (mem_inter.mp hi).1)
  have hT : T.card ≤ 2*jumps y+2-2*D.card := by
    rw [show T=S\D from rfl,card_sdiff_of_subset hDS]
    have hS := guarded_mark_card y a b
    unfold LowTransition.markCap at hS
    change S.card ≤ 2*jumps y+2-D.card at hS
    omega
  have inc : (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=r ∧ jumps x=2*r ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) ⊆
        D.biUnion A ∪ (T.powersetCard 2).biUnion B := by
    intro x hx
    obtain ⟨_,h0,hW,hJx,hf⟩ := mem_filter.mp hx
    by_cases hxD : ∃ i ∈ D, x i ≠ 0
    · obtain ⟨i,hi,hix⟩ := hxD
      have hi1 : x i=1 := Fin.ext (by have := (x i).isLt; have h : (x i).val≠0 := fun h => hix (Fin.ext h); omega)
      exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h0,hW,hJx,hi1⟩⟩)
    rcases low_transition_failure x y hJ hJx a b ha hb hf with hm | ⟨i,hi,hix⟩
    · obtain ⟨P,hSub,hP⟩ := exists_subset_card_eq hm
      have hPS : P⊆T := by
        intro i hi
        have mem := mem_filter.mp (hSub hi)
        exact mem_sdiff.mpr ⟨mem.1,fun hd => hxD ⟨i,hd,mem.2⟩⟩
      apply mem_union_right _
      exact mem_biUnion.mpr ⟨P,mem_powersetCard.mpr ⟨hPS,hP⟩,
        mem_filter.mpr ⟨mem_univ _,hW,fun i hi => (mem_filter.mp (hSub hi)).2⟩⟩
    · exact (hxD ⟨i,hi,hix⟩).elim
  have hLeft := card_biUnion_le_card_mul D A _ hA
  have hPc : (T.powersetCard 2).card≤(2*jumps y+2-2*D.card).choose 2 := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 hT
  have hRight := (card_biUnion_le_card_mul (T.powersetCard 2) B _ hB).trans (Nat.mul_le_mul_right _ hPc)
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add hLeft hRight))

theorem tight_three_guarded_shell {m r : ℕ} (y : Word (m+1))
    (hr2 : r=2) (hLen : 28 ≤ m+1) (hJ : jumps y=3)
    (a b : Fin (m+1)) (za : y a=0) (zb : y b=0)
    (ha : a∉leftChanges y∪rightChanges y) (hb : b∉leftChanges y∪rightChanges y)
    :
    (m+1-r-2).choose r ≤ (univ.filter fun x : Word (m+1) =>
      hammingDist x y ≤ r ∧ 2*r+1 < jumps x + (if x a=0 ∧ x b=0 then 2 else 0)).card := by
  classical
  have hr : 2 ≤ r := by omega
  let C := (m+1-r-2).choose r
  let P := (m+1-r-2).choose (r-1)
  let K := (m+1-2).choose (r-2)
  let W (x : Word (m+1)) := hammingDist x (fun _=>0)
  let bonus (x : Word (m+1)) : ℕ := if x a=0 ∧ x b=0 then 2 else 0
  let E : Word (m+1) ≃ Word (m+1) :=
    ⟨fun e i=>e i+y i, fun x i=>x i-y i,
      by intro x; funext i; simp, by intro x; funext i; simp⟩
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let D := (twoChangeSites y).card
  let M := LowTransition.markCap (jumps y) D
  let L := 2*jumps y+2-2*D
  have hD : D ≤ 2 := (double_card_bound y (by omega)).trans (by omega)
  let Q := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x=2*r
  let A := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x+2=2*r
  let I := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r-1 ∧ jumps x+2=2*r
  let good (x : Word (m+1)) : Prop := 2*r+1 < jumps (E x)+bonus (E x)
  let clean (x : Word (m+1)) : Prop := ∀ i∈S, x i=0
  let G := Q.filter good
  let U := A.filter clean
  let V := I.filter clean
  have hP := Nat.choose_le_choose (r-1) (show m+1-r-2 ≤ m+1-r-1 by omega)
  have hQ : Q.card=C+P := by
    have hx := card_project_run_class m (m+1-r) r (r+1) r 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
    have hsets : Q = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=(r+1)+r) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx]
    simp only [Nat.add_sub_cancel,Nat.choose_self,Nat.mul_one,C,P]
    have he := Nat.choose_succ_succ (m+1-r-2) (r-1)
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,show m+1-r-2+1=m+1-r-1 by omega,
      show r-1+1=r by omega] at he
    exact he.trans (Nat.add_comm _ _)
  have hA : (r-1)*P ≤ A.card := by
    have hx := card_project_run_class m (m+1-r) r r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : A = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [A,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,show r-1-1=r-2 by omega,
      show (r-1).choose (r-2)=r-1 by
        simpa only [show r-2+1=r-1 by omega] using Nat.choose_succ_self_right (r-2)]
    rw [Nat.mul_comm (r-1) P]
    exact Nat.mul_le_mul_right (r-1) hP
  have hI : P ≤ I.card := by
    have hx := card_project_run_class m (m+1-(r-1)) (r-1) r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : I = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r-1 ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [I,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,Nat.choose_self,Nat.mul_one]
    exact Nat.choose_le_choose _ (by omega)
  have hS : S.card ≤ M := guarded_mark_card y a b
  have hOuter : C+P ≤ G.card+D*P+L.choose 2*K := by
    have hLoss := tight_low_transition_isolated_loss hr (by omega) y (by omega) a b ha hb
    have ht := card_filter_add_card_filter_not (s:=Q) good
    change G.card + (Q.filter fun x => ¬good x).card = Q.card at ht
    have he : (Q.filter fun x => ¬good x) =
      univ.filter (fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x=2*r ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and,good,E,Equiv.coe_fn_mk,bonus,za,zb,add_zero,not_lt]
      tauto
    rw [he,hQ] at ht
    dsimp only [W] at ht
    change _ ≤ D*P+L.choose 2*K at hLoss
    omega
  have hAdjacent (i : Fin (m+1)) :
      (A.filter fun x => x i≠0).card ≤ 2*K+(if 3 ≤ r then m*(m+1-3).choose (r-3) else 0) := by
    simpa only [A,filter_filter,and_assoc,W,K] using adjacent_layer_one_mark i hr
  have hInner (i : Fin (m+1)) : (I.filter fun x => x i≠0).card≤(m+1-1).choose (r-2) := by
    have hpin := pinned_card (w:=r-1) ({i} : Finset (Fin (m+1)))
    rw [card_singleton,if_pos (show 1 ≤ r-1 by omega),show r-1-1=r-2 by omega] at hpin
    refine (card_le_card ?_).trans hpin
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2.1,
      fun j hj => mem_singleton.mp hj ▸ hi⟩
  have hPay : C ≤ G.card+U.card+V.card := by
    subst r
    have ha' := unmarked_layer A S 2 (fun i _ => by
      have hi := hAdjacent i
      simpa [K] using hi)
    have hi' := unmarked_layer I S 1 (fun i _ => by simpa using hInner i)
    change A.card ≤ U.card+S.card*2 at ha'
    change I.card ≤ V.card+S.card*1 at hi'
    have hSM := Nat.mul_le_mul_right 2 hS
    have hOuter' : C+P ≤ G.card+D*P+L.choose 2 := by simpa [K] using hOuter
    have hA' : P ≤ A.card := by simpa using hA
    have hpBound : 24 ≤ P := by simp [P,Nat.choose_one_right]; omega
    have coeff (a : Nat) (ha : a ≤ 2) :
        (8-2*a).choose 2+3*(8-a)≤(3-a)*24 := by
      interval_cases a <;> decide
    have hCost : L.choose 2+3*M ≤ (3-D)*P := by
      dsimp only [L, M, LowTransition.markCap]
      rw [hJ]
      exact (coeff D hD).trans (Nat.mul_le_mul_left _ hpBound)
    have hsum : (3-D)*P+D*P=3*P := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show D ≤ 3 by omega)]
    omega
  have hGU : Disjoint G U := by
    apply disjoint_left.mpr
    intro x hg hu
    have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.2
    have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.2
    omega
  have hGUV : Disjoint (G∪U) V := by
    apply disjoint_left.mpr
    intro x hgu hv
    have hv' := (mem_filter.mp (mem_filter.mp hv).1).2.2.1
    rcases mem_union.mp hgu with hg|hu
    · have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.1
      omega
    · have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.1
      omega
  have ht (x : Word (m+1)) (hx : clean x) (hj : jumps x+2=2*r) : good x := by
    have hmain := add_unmarked_jumps y x (fun i hi => hx i (mem_union_left _ hi))
    have hxa : x a=0 := hx a (by simp [S])
    have hxb : x b=0 := hx b (by simp [S])
    change 2*r+1 < jumps (E x)+bonus (E x)
    change jumps (E x)=_ at hmain
    have ha' : E x a=0 := by simp [E,hxa,za]
    have hb' : E x b=0 := by simp [E,hxb,zb]
    simp only [bonus,ha',hb',true_and,if_true]
    omega
  rw [←card_union_of_disjoint hGU,←card_union_of_disjoint hGUV] at hPay
  apply hPay.trans
  refine card_le_card_of_injOn E (fun x hx => ?_) E.injective.injOn
  have h : W x ≤ r ∧ good x := by
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hg|hu
      · have hg' := mem_filter.mp hg
        exact ⟨(mem_filter.mp hg'.1).2.2.1.le,hg'.2⟩
      · have hu' := mem_filter.mp hu
        obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hu'.1
        exact ⟨hw.le,ht x hu'.2 hj⟩
    · have hv := mem_filter.mp hx
      obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hv.1
      exact ⟨by rw [hw]; omega,ht x hv.2 hj⟩
  have he := hammingDist_comp (x:=x) (y:=fun _ => (0:Fin 2))
    (fun i b => b+y i) (fun _ _ _ h => add_right_cancel h)
  have hdist : hammingDist (E x) y = W x := by
    simpa only [E,Equiv.coe_fn_mk,W,zero_add] using he
  exact mem_filter.mpr ⟨mem_univ _,hdist ▸ h.1,h.2⟩

private theorem tight_three_long_interior {p q d : ℕ} (y : Sides p q)
    (hd : 4 ≤ d) (hd4 : d=4) (hJ : jumps (glue y)=3)
    (hN : 30≤(p+1)+(q+1)+2)
    (za : y.1 (Fin.last p)=0) (zb : y.2 0=0)
    (ha : (Fin.last p).castAdd (q+1) ∉ leftChanges (m:=p+1+q) (glue y)∪rightChanges (m:=p+1+q) (glue y))
    (hb : (0 : Fin (q+1)).natAdd (p+1) ∉ leftChanges (m:=p+1+q) (glue y)∪rightChanges (m:=p+1+q) (glue y)) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hRoom : d≤(p+1)+(q+1) := by omega
  let E : Sides p q ≃ Word ((p+1)+(q+1)) := appendChoice (p+1) (q+1)
  let a := (Fin.last p).castAdd (q+1)
  let b := (0 : Fin (q+1)).natAdd (p+1)
  have hza : glue y a=0 := by simpa [glue,a] using za
  have hzb : glue y b=0 := by simpa [glue,b] using zb
  have h := tight_three_guarded_shell (m:=p+1+q) (r:=d-2) (glue y)
    (by omega) (by omega) hJ a b hza hzb ha hb

  rw [show p+1+q+1-(d-2)-2=((p+1)+(q+1))-d by omega] at h
  have hR : (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
    apply h.trans
    rw [card_filter]
    let counted (i : Word ((p+1)+(q+1))) : ℕ :=
      if hammingDist i (glue y)≤d-2 ∧ 2*(d-2)+1 < jumps i+(if i a=0 ∧ i b=0 then 2 else 0)
      then 1 else 0
    change (∑ i, counted i) ≤ _
    rw [← E.sum_comp counted]
    unfold interiorResidual
    apply sum_le_sum
    intro x _
    change (if hammingDist (glue x) (glue y)≤d-2 ∧
        2*(d-2)+1 < jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
      then 1 else 0) ≤ _
    by_cases hx : hammingDist (glue x) (glue y)≤d-2 ∧
        2*(d-2)+1 < jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
    · rw [if_pos hx]
      have hhpost := hx.2
      simp only [a,b,glue,Fin.append_left,Fin.append_right] at hhpost
      have score := seam_score (x.1 (Fin.last p)) (x.2 0) (jumps (glue x))
        (hammingDist (glue x) (glue y)) (d-2) hx.1 hhpost
      rw [show 2*(d-2)+1=2*d-3 by omega,show d-2+2=d by omega] at score
      exact score.trans (Nat.le_add_right _ _)
    · rw [if_neg hx]
      exact Nat.zero_le _
  exact interior_comparison_of_residual y (by omega) hRoom hR

end R5Endpoint.RunCounts.Deletion
namespace ThirdDiagonal
open _root_.H1Aux.R5Endpoint.InteriorTransfer
theorem r5_radius_four_three_jumps_long {n d : ℕ} (y : Word n) (hd : 4 ≤ d)
    (hd4 : d=4) (hJ : jumps y=3) (hN : 30 ≤ n) : ExactDiagonalStep d y := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨a,hA,hs⟩ := six_equal_of_long y (by omega)
  let p := a+1
  let q := m-(a+4)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hn : m+1=(p+1)+2+(q+1) := by dsimp [p,q]; omega
  let z : Word ((p+1)+2+(q+1)) := fun i => y (i.cast hn.symm)
  have eq (t : Fin 5) :
      z ⟨a+t.val,by have := t.isLt; omega⟩ = z ⟨a+t.val+1,by have := t.isLt; omega⟩ := hs t
  have h0 := eq ⟨0,by decide⟩
  have h1 := eq ⟨1,by decide⟩
  have h2 := eq ⟨2,by decide⟩
  have h3 := eq ⟨3,by decide⟩
  have h4 := eq ⟨4,by decide⟩
  have hp : z ⟨p+1,by omega⟩=z ⟨p+2,by omega⟩ := h2
  apply exact_step_cast hn y
  refine exact_from_cut (a:=(p+1)+1+(q+1)) (b:=(p+1)+(q+1))
    z ⟨p+1,by omega⟩ ⟨p+2,by omega⟩ rfl hp (by omega) (by omega) ?_
  apply extend_pair (k:=2*d-3) (k':=2*(d-1)-3) (d:=d) z hp
  intro sides hGlue
  let v : Word ((p+1)+(q+1)) := cutWord z (p+1) 2 (by omega)
  have hv := FlatPairSelection.trim_count z hp
  have hflat : z ⟨p,by omega⟩=z ⟨p+1,by omega⟩ := h1
  have htrim : jumps z = jumps v := by
    change jumps z = jumps v + _ at hv
    simpa only [hflat,ne_eq,not_true_eq_false,false_and,if_false,Nat.add_zero] using hv
  have hZ : jumps z=jumps y := jumps_cast hn.symm y
  have further : jumps (glue sides)=jumps y := by
    rw [←hZ,htrim,funext hGlue]
    unfold jumps
    have preserve (b c t : Fin 2) : b+t≠c+t ↔ b≠c := by simp
    simp only [preserve]
    rfl
  let cut₀ : Fin (p+1+q) := ⟨a,by omega⟩
  let cut₁ : Fin (p+1+q) := ⟨a+1,by omega⟩
  let cut₂ : Fin (p+1+q) := ⟨a+2,by omega⟩
  have same (i : Fin ((p+1)+(q+1))) (hi : a ≤ i.val) (hj : i.val ≤ a+3) : glue sides i=0 := by
    rw [hGlue]
    have he : cutWord z (p+1) 2 (by omega) i=z ⟨a+2,by omega⟩ := by
      have choices : i.val=a ∨ i.val=a+1 ∨ i.val=a+2 ∨ i.val=a+3 := by omega
      rcases choices with hh|hh|hh|hh
      · have h : i=⟨a,by omega⟩ := Fin.ext hh
        rw [h]
        simpa [cutWord,p,show a < a+1+1 by omega] using h0.trans h1
      · have h : i=⟨a+1,by omega⟩ := Fin.ext hh
        rw [h]
        simpa [cutWord,p,show a+1 < a+1+1 by omega] using h1
      · have h : i=⟨a+2,by omega⟩ := Fin.ext hh
        rw [h]
        have hde : z ⟨a+4,by omega⟩=z ⟨a+2,by omega⟩ := h3.symm.trans h2.symm
        simpa [cutWord,p] using hde
      · have h : i=⟨a+3,by omega⟩ := Fin.ext hh
        rw [h]
        have hde : z ⟨a+5,by omega⟩=z ⟨a+2,by omega⟩ := h4.symm.trans (h3.symm.trans h2.symm)
        simpa [cutWord,p,Nat.add_assoc] using hde
    rw [he]
    have h (b : Fin 2) : b+b=0 := by fin_cases b <;> decide
    exact h _
  have leftEq : (Fin.last p).castAdd (q+1)=cut₀.succ := Fin.ext rfl
  have rightEq : (0 : Fin (q+1)).natAdd (p+1)=cut₁.succ := Fin.ext rfl
  have zL : glue sides cut₀.succ=0 := same _ (by change a ≤ a+1; omega) (by change a+1 ≤ a+3; omega)
  have zR : glue sides cut₁.succ=0 := same _ (by change a ≤ a+2; omega) (by change a+2 ≤ a+3; omega)
  have q0 : glue sides cut₀.castSucc=0 := same _ (by change a ≤ a; omega) (by change a ≤ a+3; omega)
  have q1 : glue sides cut₁.castSucc=0 := zL
  have q2 : glue sides cut₂.castSucc=0 := zR
  have q3 : glue sides cut₂.succ=0 := same _ (by change a ≤ a+3; omega) (by change a+3 ≤ a+3; omega)
  apply tight_three_long_interior sides hd hd4 (further.trans hJ) (by dsimp [p,q]; omega)
  · simpa only [←leftEq, glue, Fin.append_left] using zL
  · simpa only [←rightEq, glue, Fin.append_right] using zR
  · rw [leftEq]
    exact flat_guard _ cut₀ cut₁ rfl (q0.trans zL.symm) (q1.trans zR.symm)
  · rw [rightEq]
    exact flat_guard _ cut₁ cut₂ rfl (q1.trans zR.symm) (q2.trans q3.symm)

end ThirdDiagonal
open Finset OMA.S_mo_491521 _root_.H1Aux.R5Endpoint
open _root_.H1Aux.R5Endpoint.RunCounts _root_.H1Aux.R5Endpoint.R5PathEdges
open _root_.H1Aux.R5Endpoint.RunCounts.Deletion

namespace HighMarkedShell

/-- Each marked error can cancel at most two changing path edges. -/
theorem cancelled_le_twice_marked {m : ℕ} (x y : Word (m+1)) :
    (univ.filter (fun i : Fin m => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ)).card ≤ 2*((leftChanges y ∪ rightChanges y).filter fun i => x i≠0).card := by
  classical
  let hit := univ.filter (fun i : Fin m => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ)
  let W := (leftChanges y ∪ rightChanges y).filter (fun i => x i≠0)
  have hR : (hit.filter fun i => x i.castSucc≠0).card ≤ W.card := by
    refine card_le_card_of_injOn Fin.castSucc ?_ (Fin.castSucc_injective _).injOn
    intro i hi
    obtain ⟨h,hn⟩ := mem_filter.mp hi
    have hc := (mem_filter.mp h).2.1
    exact mem_filter.mpr ⟨mem_union_right _ ((mem_rightChanges y i).mpr hc),hn⟩
  have hL : (hit.filter fun i => ¬ x i.castSucc≠0).card ≤ W.card := by
    refine card_le_card_of_injOn Fin.succ ?_ (Fin.succ_injective _).injOn
    intro i hi
    obtain ⟨h,hn⟩ := mem_filter.mp hi
    obtain ⟨hc,hx⟩ := (mem_filter.mp h).2
    have he : x i.castSucc=0 := by simpa using hn
    have hs : x i.succ≠0 := fun e => hx (he.trans e.symm)
    exact mem_filter.mpr ⟨mem_union_left _ ((mem_leftChanges y i).mpr hc),hs⟩
  have hp := card_filter_add_card_filter_not (s:=hit) (fun i => x i.castSucc≠0)
  change hit.card ≤ 2*W.card
  omega

/-- For at least four center transitions, one marked error cannot spoil
an isolated outer-shell word, including the case of a double-change site. -/
theorem failure_requires_two_marks {m r : ℕ} (x y : Word (m+1))
    (hJ : 4 ≤ jumps y) (hJx : jumps x=2*r)
    (a b : Fin (m+1)) (ha : a∉leftChanges y∪rightChanges y)
    (hb : b∉leftChanges y∪rightChanges y)
    (hf : jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) :
    2 ≤ (((leftChanges y∪rightChanges y)∪{a,b}).filter fun i => x i≠0).card := by
  classical
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let T := S.filter fun i => x i≠0
  let W := (leftChanges y∪rightChanges y).filter fun i => x i≠0
  let hits := univ.filter fun i : Fin m => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ
  have hCost := edge_cost (changeEdges y) y x (fun i => by simp [changeEdges])
  rw [changeEdges_card,hJx] at hCost
  have hhit : (∑ i : Fin m, if i∈changeEdges y ∧ x i.castSucc≠x i.succ then 1 else 0) =
      hits.card := by
    dsimp only [hits]
    rw [card_filter]
    simp only [changeEdges,mem_filter,mem_univ,true_and]
  rw [hhit] at hCost
  have hWT : W⊆T := by
    intro i hi
    exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  change 2 ≤ T.card
  by_contra! hT
  have hW : W.card ≤ 1 := (card_le_card hWT).trans (by omega)
  have hH := cancelled_le_twice_marked x y
  change hits.card ≤ 2*W.card at hH
  by_cases hz : x a=0 ∧ x b=0
  · rw [if_pos hz] at hf
    omega
  · rw [if_neg hz] at hf
    have oneMore (g : Fin (m+1)) (hg : g∈S) (hg' : g∉leftChanges y∪rightChanges y)
        (hgne : x g≠0) : W.card < T.card :=
      card_lt_card ((ssubset_iff_of_subset hWT).2
        ⟨g,mem_filter.mpr ⟨hg,hgne⟩,fun h => hg' (mem_filter.mp h).1⟩)
    rcases not_and_or.mp hz with h|h
    · have ht := oneMore a (by simp [S]) ha h
      omega
    · have ht := oneMore b (by simp [S]) hb h
      omega

def doubleChangeSites {m : ℕ} (y : Word (m+1)) : Finset (Fin (m+1)) :=
  leftChanges y ∩ rightChanges y

/-- If no erroneous position is incident to two center transitions, assign each
cancelled edge to its unique erroneous endpoint. This assignment is injective. -/
theorem cancelled_le_marked_of_no_double {m : ℕ} (x y : Word (m+1))
    (hDouble : ∀ i ∈ doubleChangeSites y, x i=0) :
    (univ.filter (fun i : Fin m => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ)).card ≤
      ((leftChanges y ∪ rightChanges y).filter fun i => x i≠0).card := by
  classical
  let hit := univ.filter (fun i : Fin m => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ)
  let W := (leftChanges y ∪ rightChanges y).filter (fun i => x i≠0)
  let charge (i : Fin m) : Fin (m+1) := if x i.castSucc≠0 then i.castSucc else i.succ
  have charge_right (i : Fin m) (hi : i ∈ hit) (hx : x i.castSucc≠0) :
      i.castSucc ∈ W ∧ i.castSucc ∈ rightChanges y :=
    let hc := (mem_rightChanges y i).mpr (mem_filter.mp hi).2.1
    ⟨mem_filter.mpr ⟨mem_union_right _ hc,hx⟩,hc⟩
  have charge_left (i : Fin m) (hi : i ∈ hit) (hx : ¬x i.castSucc≠0) :
      i.succ ∈ W ∧ i.succ ∈ leftChanges y := by
    obtain ⟨hc,he⟩ := (mem_filter.mp hi).2
    have hs : x i.succ≠0 := fun e => he ((not_ne_iff.mp hx).trans e.symm)
    have hl := (mem_leftChanges y i).mpr hc
    exact ⟨mem_filter.mpr ⟨mem_union_left _ hl,hs⟩,hl⟩
  have no_overlap {i j : Fin m} (hi : i ∈ hit) (hj : j ∈ hit)
      (hx : x i.castSucc≠0) (hy : ¬x j.castSucc≠0) :
      i.castSucc≠j.succ := by
    intro e
    exact hx (hDouble _ (mem_inter.mpr ⟨e.symm ▸ (charge_left j hj hy).2,
      (charge_right i hi hx).2⟩))
  change hit.card ≤ W.card
  refine card_le_card_of_injOn charge ?_ ?_
  · intro i hi
    change charge i ∈ W
    by_cases hx : x i.castSucc≠0
    · simpa only [charge,if_pos hx] using (charge_right i hi hx).1
    · simpa only [charge,if_neg hx] using (charge_left i hi hx).1
  · intro i hi j hj hEq
    by_cases hx : x i.castSucc≠0 <;> by_cases hy : x j.castSucc≠0
    · exact Fin.castSucc_injective _ (by simpa only [charge,if_pos hx,if_pos hy] using hEq)
    · exact (no_overlap hi hj hx hy (by simpa only [charge,if_pos hx,if_neg hy] using hEq)).elim
    · exact (no_overlap hj hi hy hx (by simpa only [charge,if_neg hx,if_pos hy] using hEq.symm)).elim
    · exact Fin.succ_injective _ (by simpa only [charge,if_neg hx,if_neg hy] using hEq)

/-- When the center has at least twice as many transitions as errors,
a failed isolated outer-shell word hits a double-change site. -/
theorem failure_hits_double_at_high_transition {m r : ℕ} (x y : Word (m+1))
    (hJ : 2*r ≤ jumps y) (hJx : jumps x=2*r)
    (hW : hammingDist x (fun _ => 0)=r)
    (a b : Fin (m+1)) (ha : a∉leftChanges y∪rightChanges y)
    (hb : b∉leftChanges y∪rightChanges y)
    (hf : jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) :
    ∃ i ∈ doubleChangeSites y, x i≠0 := by
  classical
  by_contra! hDouble
  let W := (leftChanges y∪rightChanges y).filter fun i => x i≠0
  let E := univ.filter fun i : Fin (m+1) => x i≠0
  let hits := univ.filter fun i : Fin m => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ
  have hc := cancelled_le_marked_of_no_double x y hDouble
  change hits.card ≤ W.card at hc
  have hCost := edge_cost (changeEdges y) y x (fun i => by simp [changeEdges])
  rw [changeEdges_card,hJx] at hCost
  have hhit : (∑ i : Fin m, if i∈changeEdges y ∧ x i.castSucc≠x i.succ then 1 else 0) =
      hits.card := by
    dsimp only [hits]
    rw [card_filter]
    simp only [changeEdges,mem_filter,mem_univ,true_and]
  rw [hhit] at hCost
  have hWE : W⊆E := fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have hE : E.card=r := hW
  by_cases hz : x a=0 ∧ x b=0
  · rw [if_pos hz] at hf
    have hW' := card_le_card hWE
    omega
  · rw [if_neg hz] at hf
    have fewer {i : Fin (m+1)} (hm : i∉leftChanges y∪rightChanges y) (hn : x i≠0) :
        W.card < E.card :=
      card_lt_card ((ssubset_iff_of_subset hWE).mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩,fun h => hm (mem_filter.mp h).1⟩)
    rcases not_and_or.mp hz with h | h
    · have ht := fewer ha h
      omega
    · have ht := fewer hb h
      omega

private def markedErrors {m : Nat} (x y : Word (m+1)) (a b : Fin (m+1)) :
    Finset (Fin (m+1)) := ((leftChanges y ∪ rightChanges y) ∪ {a,b}).filter fun i => x i≠0

private def cancelled {m : Nat} (x y : Word (m+1)) : Finset (Fin m) :=
  univ.filter fun i => y i.castSucc≠y i.succ ∧ x i.castSucc≠x i.succ

private theorem cancel_identity {m : Nat} (x y : Word (m+1)) :
    jumps (fun i => x i+y i) + 2*(cancelled x y).card = jumps x+jumps y := by
  have c := edge_cost (changeEdges y) y x (fun i => by simp [changeEdges])
  rw [changeEdges_card] at c
  have hc : (cancelled x y).card =
      ∑ i : Fin m, if i∈changeEdges y ∧ x i.castSucc≠x i.succ then 1 else 0 := by
    rw [cancelled,card_filter]
    simp only [changeEdges,mem_filter,mem_univ,true_and]
  rw [hc]
  exact c

/-- The cut guards can touch changing edges, provided neither is a
double-change site. A lost isolated word still needs two marked errors. -/
theorem failed_guard_needs_two_marks {m r : Nat} (x y : Word (m+1))
    (hJ : 4 ≤ jumps y) (hJx : jumps x=2*r)
    (a b : Fin (m+1)) (ha : a∉doubleChangeSites y) (hb : b∉doubleChangeSites y)
    (hf : jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) :
    2≤(markedErrors x y a b).card := by
  classical
  let W := (leftChanges y∪rightChanges y).filter fun i => x i≠0
  let T := markedErrors x y a b
  have hWT : W⊆T := fun _ hi => mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hi).1,
    (mem_filter.mp hi).2⟩
  change 2 ≤ T.card
  by_contra! hSmall
  have hW : W.card ≤ 1 := (card_le_card hWT).trans (by omega)
  have identity := cancel_identity x y
  rw [hJx] at identity
  by_cases untouched : x a=0 ∧ x b=0
  · rw [if_pos untouched] at hf
    have hCancel := cancelled_le_twice_marked x y
    change (cancelled x y).card ≤ 2*W.card at hCancel
    omega
  · rw [if_neg untouched] at hf
    have one (g : Fin (m+1)) (hg : g∈({a,b}:Finset (Fin (m+1))))
        (hgd : g∉doubleChangeSites y) (hxg : x g≠0) :
        ∀ i∈doubleChangeSites y, x i=0 := by
      intro i hi
      by_contra hxi
      have hiT : i∈T := mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ (mem_inter.mp hi).1),hxi⟩
      have hgT : g∈T := mem_filter.mpr ⟨mem_union_right _ hg,hxg⟩
      have eq := card_le_one.mp (show T.card ≤ 1 by omega) _ hgT _ hiT
      exact hgd (eq.symm ▸ hi)
    have noDouble : ∀ i∈doubleChangeSites y, x i=0 := by
      rcases not_and_or.mp untouched with h | h
      · exact one a (by simp) ha h
      · exact one b (by simp) hb h
    have hCancel := cancelled_le_marked_of_no_double x y noDouble
    change (cancelled x y).card ≤ W.card at hCancel
    omega

/-- A lost isolated word also hits a cut guard or a double-change
site when the center has at least twice as many transitions as errors. -/
theorem failed_guard_hits_critical {m r : Nat} (x y : Word (m+1))
    (hJ : 2*r ≤ jumps y) (hJx : jumps x=2*r) (hW : hammingDist x (fun _=>0)=r)
    (a b : Fin (m+1))
    (hf : jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤2*r+1) :
    ∃ i∈doubleChangeSites y ∪ {a,b}, x i≠0 := by
  classical
  by_contra! good
  have ha : x a=0 := good a (by simp)
  have hb : x b=0 := good b (by simp)
  rw [if_pos ⟨ha,hb⟩] at hf
  have hCancel := cancelled_le_marked_of_no_double x y (fun i hi => good i (mem_union_left _ hi))
  change (cancelled x y).card ≤ _ at hCancel
  have hLimit : ((leftChanges y∪rightChanges y).filter fun i => x i≠0).card ≤ r := by
    rw [←hW]
    exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
  have identity := cancel_identity x y
  rw [hJx] at identity
  omega

/-- The exact complement of pairs hitting the distinguished positions. -/
theorem card_pairs_hitting {α : Type} [DecidableEq α] (S Q : Finset α) (sub : Q⊆S) :
    ((S.powersetCard 2).filter fun P => ∃ i∈P, i∈Q).card =
      S.card.choose 2 - (S.card-Q.card).choose 2 := by
  classical
  have complement : ((S.powersetCard 2).filter fun P => ¬∃ i∈P, i∈Q) =
      (S\Q).powersetCard 2 := by
    ext P
    simp only [mem_filter,mem_powersetCard,not_exists,not_and,subset_iff,mem_sdiff]
    constructor
    · rintro ⟨⟨hS,h2⟩,hQ⟩
      exact ⟨fun i hi => ⟨hS hi,hQ _ hi⟩,h2⟩
    · rintro ⟨hS,h2⟩
      exact ⟨⟨fun i hi => (hS hi).1,h2⟩,fun i hi => (hS hi).2⟩
  have partition := card_filter_add_card_filter_not (s:=S.powersetCard 2)
    (fun P => ∃ i∈P, i∈Q)
  rw [complement,card_powersetCard,card_powersetCard,card_sdiff_of_subset sub] at partition
  omega


end HighMarkedShell

namespace R5Endpoint.RunCounts.Deletion

private theorem double_isolated_loss {m : ℕ}
    (y : Word (m+1)) (hJ : 4 ≤ jumps y)
    (a b : Fin (m+1)) (ha : a∉leftChanges y∪rightChanges y)
    (hb : b∉leftChanges y∪rightChanges y) :
    (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=2 ∧ jumps x=4 ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤5).card ≤
      (twoChangeSites y).card * LowTransition.markCap (jumps y) (twoChangeSites y).card := by
  classical
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let D := twoChangeSites y
  let F (i j : Fin (m+1)) := pinned 2 {i,j}
  let B (i : Fin (m+1)) := (S.erase i).biUnion (F i)
  have hF (i j : Fin (m+1)) (hj : j∈S.erase i) : (F i j).card ≤ 1 := by
    have hne : i≠j := (mem_erase.mp hj).1.symm
    have h := pinned_card (w:=2) ({i,j} : Finset (Fin (m+1)))
    rw [card_pair hne] at h
    simpa [F] using h
  have hB (i : Fin (m+1)) :
      (B i).card ≤ LowTransition.markCap (jumps y) D.card := by
    exact (card_biUnion_le_card_mul (S.erase i) (F i) 1 (hF i)).trans
      (by simpa using (card_le_card (erase_subset i S)).trans (guarded_mark_card y a b))
  have inc : (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=2 ∧ jumps x=4 ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤5) ⊆ D.biUnion B := by
    intro x hx
    obtain ⟨_,_,hW,hJx,hf⟩ := mem_filter.mp hx
    obtain ⟨i,hi,hxi⟩ := HighMarkedShell.failure_hits_double_at_high_transition (r:=2)
      x y hJ hJx hW a b ha hb hf
    let T := S.filter fun j => x j≠0
    have hMarks : 2 ≤ T.card :=
      HighMarkedShell.failure_requires_two_marks (r:=2) x y hJ hJx a b ha hb hf
    have hiD : i∈D := hi
    have hiS : i∈S := mem_union_left _ (mem_union_left _ (mem_inter.mp hiD).1)
    have hRest : 0 < (T.erase i).card := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hiS,hxi⟩ : i∈T)]
      exact Nat.sub_pos_of_lt hMarks
    obtain ⟨j,hj⟩ := card_pos.mp hRest
    have hjT := (mem_erase.mp hj).2
    have hjS := (mem_filter.mp hjT).1
    have hxj := (mem_filter.mp hjT).2
    refine mem_biUnion.mpr ⟨i,hiD,mem_biUnion.mpr ⟨j,
      mem_erase.mpr ⟨(mem_erase.mp hj).1,hjS⟩,?_⟩⟩
    refine mem_filter.mpr ⟨mem_univ _,hW,?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hxi
    · exact mem_singleton.mp hk ▸ hxj
  exact (card_le_card inc).trans (card_biUnion_le_card_mul D B _ (fun i _ => hB i))

theorem double_guarded_shell {m r : ℕ} (y : Word (m+1))
    (hr2 : r=2) (hLen : 2*r+2 ≤ m+1) (hJ : 4 ≤ jumps y)
    (a b : Fin (m+1)) (za : y a=0) (zb : y b=0)
    (ha : a∉leftChanges y∪rightChanges y) (hb : b∉leftChanges y∪rightChanges y)
    (hBudget : ∀ D ≤ jumps y-1, (D+3)*(2*jumps y+2-D) ≤ 3*(m+1-r-2)) :
    (m+1-r-2).choose r ≤ (univ.filter fun x : Word (m+1) =>
      hammingDist x y ≤ r ∧ 2*r+1 < jumps x + (if x a=0 ∧ x b=0 then 2 else 0)).card := by
  classical
  have hr : 2 ≤ r := by omega
  let C := (m+1-r-2).choose r
  let P := (m+1-r-2).choose (r-1)
  let K := (m+1-2).choose (r-2)
  let W (x : Word (m+1)) := hammingDist x (fun _=>0)
  let bonus (x : Word (m+1)) : ℕ := if x a=0 ∧ x b=0 then 2 else 0
  let E : Word (m+1) ≃ Word (m+1) :=
    ⟨fun e i=>e i+y i, fun x i=>x i-y i,
      by intro x; funext i; simp, by intro x; funext i; simp⟩
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let D := (twoChangeSites y).card
  let M := LowTransition.markCap (jumps y) D
  let Q := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x=2*r
  let A := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x+2=2*r
  let I := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r-1 ∧ jumps x+2=2*r
  let good (x : Word (m+1)) : Prop := 2*r+1 < jumps (E x)+bonus (E x)
  let clean (x : Word (m+1)) : Prop := ∀ i∈S, x i=0
  let G := Q.filter good
  let U := A.filter clean
  let V := I.filter clean
  have hP := Nat.choose_le_choose (r-1) (show m+1-r-2 ≤ m+1-r-1 by omega)
  have hQ : Q.card=C+P := by
    have hx := card_project_run_class m (m+1-r) r (r+1) r 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
    have hsets : Q = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=(r+1)+r) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx]
    simp only [Nat.add_sub_cancel,Nat.choose_self,Nat.mul_one,C,P]
    have he := Nat.choose_succ_succ (m+1-r-2) (r-1)
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,show m+1-r-2+1=m+1-r-1 by omega,
      show r-1+1=r by omega] at he
    exact he.trans (Nat.add_comm _ _)
  have hA : (r-1)*P ≤ A.card := by
    have hx := card_project_run_class m (m+1-r) r r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : A = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [A,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,show r-1-1=r-2 by omega,
      show (r-1).choose (r-2)=r-1 by
        simpa only [show r-2+1=r-1 by omega] using Nat.choose_succ_self_right (r-2)]
    rw [Nat.mul_comm (r-1) P]
    exact Nat.mul_le_mul_right (r-1) hP
  have hI : P ≤ I.card := by
    have hx := card_project_run_class m (m+1-(r-1)) (r-1) r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : I = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r-1 ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [I,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,Nat.choose_self,Nat.mul_one]
    exact Nat.choose_le_choose _ (by omega)
  have hS : S.card ≤ M := guarded_mark_card y a b
  have hOuter : C+P ≤ G.card+D*M := by
    have hLoss := double_isolated_loss y hJ a b ha hb
    subst r
    have ht := card_filter_add_card_filter_not (s:=Q) good
    change G.card + (Q.filter fun x => ¬good x).card = Q.card at ht
    have he : (Q.filter fun x => ¬good x) =
      univ.filter (fun x : Word (m+1) => x 0=0 ∧ W x=2 ∧ jumps x=4 ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤5) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and,good,E,Equiv.coe_fn_mk,bonus,za,zb,add_zero,not_lt]
      tauto
    rw [he,hQ] at ht
    dsimp only [W] at ht
    change _ ≤ D*M at hLoss
    omega
  have hAdjacent (i : Fin (m+1)) :
      (A.filter fun x => x i≠0).card ≤ 2*K+(if 3 ≤ r then m*(m+1-3).choose (r-3) else 0) := by
    simpa only [A,filter_filter,and_assoc,W,K] using adjacent_layer_one_mark i hr
  have hInner (i : Fin (m+1)) : (I.filter fun x => x i≠0).card≤(m+1-1).choose (r-2) := by
    have hpin := pinned_card (w:=r-1) ({i} : Finset (Fin (m+1)))
    rw [card_singleton,if_pos (show 1 ≤ r-1 by omega),show r-1-1=r-2 by omega] at hpin
    refine (card_le_card ?_).trans hpin
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2.1,
      fun j hj => mem_singleton.mp hj ▸ hi⟩
  have hPay : C ≤ G.card+U.card+V.card := by
    subst r
    have ha' := unmarked_layer A S 2 (fun i _ => by
      have hi := hAdjacent i
      simpa [K] using hi)
    have hi' := unmarked_layer I S 1 (fun i _ => by simpa using hInner i)
    change A.card ≤ U.card+S.card*2 at ha'
    change I.card ≤ V.card+S.card*1 at hi'
    have hSM := Nat.mul_le_mul_right 2 hS
    have hA' : P ≤ A.card := by simpa using hA
    have hCost : (D+3)*M ≤ 3*P := by
      have hD : D ≤ jumps y-1 := double_card_bound y (by omega)
      simpa [P,M,LowTransition.markCap,Nat.choose_one_right] using hBudget D hD
    rw [Nat.add_mul] at hCost
    omega
  have hGU : Disjoint G U := by
    apply disjoint_left.mpr
    intro x hg hu
    have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.2
    have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.2
    omega
  have hGUV : Disjoint (G∪U) V := by
    apply disjoint_left.mpr
    intro x hgu hv
    have hv' := (mem_filter.mp (mem_filter.mp hv).1).2.2.1
    rcases mem_union.mp hgu with hg|hu
    · have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.1
      omega
    · have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.1
      omega
  have ht (x : Word (m+1)) (hx : clean x) (hj : jumps x+2=2*r) : good x := by
    have hmain := add_unmarked_jumps y x (fun i hi => hx i (mem_union_left _ hi))
    have hxa : x a=0 := hx a (by simp [S])
    have hxb : x b=0 := hx b (by simp [S])
    change 2*r+1 < jumps (E x)+bonus (E x)
    change jumps (E x)=_ at hmain
    have ha' : E x a=0 := by simp [E,hxa,za]
    have hb' : E x b=0 := by simp [E,hxb,zb]
    simp only [bonus,ha',hb',true_and,if_true]
    omega
  rw [←card_union_of_disjoint hGU,←card_union_of_disjoint hGUV] at hPay
  apply hPay.trans
  refine card_le_card_of_injOn E (fun x hx => ?_) E.injective.injOn
  have h : W x ≤ r ∧ good x := by
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hg|hu
      · have hg' := mem_filter.mp hg
        exact ⟨(mem_filter.mp hg'.1).2.2.1.le,hg'.2⟩
      · have hu' := mem_filter.mp hu
        obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hu'.1
        exact ⟨hw.le,ht x hu'.2 hj⟩
    · have hv := mem_filter.mp hx
      obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hv.1
      exact ⟨by rw [hw]; omega,ht x hv.2 hj⟩
  have he := hammingDist_comp (x:=x) (y:=fun _ => (0:Fin 2))
    (fun i b => b+y i) (fun _ _ _ h => add_right_cancel h)
  have hdist : hammingDist (E x) y = W x := by
    simpa only [E,Equiv.coe_fn_mk,W,zero_add] using he
  exact mem_filter.mpr ⟨mem_univ _,hdist ▸ h.1,h.2⟩

private theorem double_guarded_long_interior {p q d : ℕ} (y : Sides p q)
    (hd : 4 ≤ d) (hd4 : d=4) (hJ : 4 ≤ jumps (glue y))
    (hN : 8≤(p+1)+(q+1)+2)
    (hBudget : ∀ D ≤ jumps (glue y)-1, (D+3)*(2*jumps (glue y)+2-D) ≤ 3*((p+1)+(q+1)+2-6))
    (za : y.1 (Fin.last p)=0) (zb : y.2 0=0)
    (ha : (Fin.last p).castAdd (q+1) ∉ leftChanges (m:=p+1+q) (glue y)∪rightChanges (m:=p+1+q) (glue y))
    (hb : (0 : Fin (q+1)).natAdd (p+1) ∉ leftChanges (m:=p+1+q) (glue y)∪rightChanges (m:=p+1+q) (glue y)) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hRoom : d≤(p+1)+(q+1) := by omega
  let E : Sides p q ≃ Word ((p+1)+(q+1)) := appendChoice (p+1) (q+1)
  let a := (Fin.last p).castAdd (q+1)
  let b := (0 : Fin (q+1)).natAdd (p+1)
  have hza : glue y a=0 := by simpa [glue,a] using za
  have hzb : glue y b=0 := by simpa [glue,b] using zb
  have h := double_guarded_shell (m:=p+1+q) (r:=d-2) (glue y)
    (by omega) (by omega) hJ a b hza hzb ha hb (by
      rw [show p+1+q+1-(d-2)-2=(p+1)+(q+1)+2-6 by omega]
      exact hBudget)
  rw [show p+1+q+1-(d-2)-2=((p+1)+(q+1))-d by omega] at h
  have hR : (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
    apply h.trans
    rw [card_filter]
    let counted (i : Word ((p+1)+(q+1))) : ℕ :=
      if hammingDist i (glue y)≤d-2 ∧ 2*(d-2)+1 < jumps i+(if i a=0 ∧ i b=0 then 2 else 0)
      then 1 else 0
    change (∑ i, counted i) ≤ _
    rw [← E.sum_comp counted]
    unfold interiorResidual
    apply sum_le_sum
    intro x _
    change (if hammingDist (glue x) (glue y)≤d-2 ∧
        2*(d-2)+1 < jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
      then 1 else 0) ≤ _
    by_cases hx : hammingDist (glue x) (glue y)≤d-2 ∧
        2*(d-2)+1 < jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
    · rw [if_pos hx]
      have hhpost := hx.2
      simp only [a,b,glue,Fin.append_left,Fin.append_right] at hhpost
      have score := seam_score (x.1 (Fin.last p)) (x.2 0) (jumps (glue x))
        (hammingDist (glue x) (glue y)) (d-2) hx.1 hhpost
      rw [show 2*(d-2)+1=2*d-3 by omega,show d-2+2=d by omega] at score
      exact score.trans (Nat.le_add_right _ _)
    · rw [if_neg hx]
      exact Nat.zero_le _
  exact interior_comparison_of_residual y (by omega) hRoom hR

end R5Endpoint.RunCounts.Deletion
namespace ThirdDiagonal
open _root_.H1Aux.R5Endpoint.InteriorTransfer
theorem r5_radius_four_double_guarded {n d : ℕ} (y : Word n) (hd : 4 ≤ d)
    (hd4 : d=4) (hJ : 4 ≤ jumps y)
    (hLong : 5*(jumps y+1)<n)
    (hBudget : ∀ D ≤ jumps y-1, (D+3)*(2*jumps y+2-D) ≤ 3*(n-6)) : ExactDiagonalStep d y := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨a,hA,hs⟩ := six_equal_of_long y hLong
  let p := a+1
  let q := m-(a+4)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hn : m+1=(p+1)+2+(q+1) := by dsimp [p,q]; omega
  let z : Word ((p+1)+2+(q+1)) := fun i => y (i.cast hn.symm)
  have eq (t : Fin 5) :
      z ⟨a+t.val,by have := t.isLt; omega⟩ = z ⟨a+t.val+1,by have := t.isLt; omega⟩ := hs t
  have h0 := eq ⟨0,by decide⟩
  have h1 := eq ⟨1,by decide⟩
  have h2 := eq ⟨2,by decide⟩
  have h3 := eq ⟨3,by decide⟩
  have h4 := eq ⟨4,by decide⟩
  have hp : z ⟨p+1,by omega⟩=z ⟨p+2,by omega⟩ := h2
  apply exact_step_cast hn y
  refine exact_from_cut (a:=(p+1)+1+(q+1)) (b:=(p+1)+(q+1))
    z ⟨p+1,by omega⟩ ⟨p+2,by omega⟩ rfl hp (by omega) (by omega) ?_
  apply extend_pair (k:=2*d-3) (k':=2*(d-1)-3) (d:=d) z hp
  intro sides hGlue
  let v : Word ((p+1)+(q+1)) := cutWord z (p+1) 2 (by omega)
  have hv := FlatPairSelection.trim_count z hp
  have hflat : z ⟨p,by omega⟩=z ⟨p+1,by omega⟩ := h1
  have htrim : jumps z = jumps v := by
    change jumps z = jumps v + _ at hv
    simpa only [hflat,ne_eq,not_true_eq_false,false_and,if_false,Nat.add_zero] using hv
  have hZ : jumps z=jumps y := jumps_cast hn.symm y
  have further : jumps (glue sides)=jumps y := by
    rw [←hZ,htrim,funext hGlue]
    unfold jumps
    have preserve (b c t : Fin 2) : b+t≠c+t ↔ b≠c := by simp
    simp only [preserve]
    rfl
  let cut₀ : Fin (p+1+q) := ⟨a,by omega⟩
  let cut₁ : Fin (p+1+q) := ⟨a+1,by omega⟩
  let cut₂ : Fin (p+1+q) := ⟨a+2,by omega⟩
  have same (i : Fin ((p+1)+(q+1))) (hi : a ≤ i.val) (hj : i.val ≤ a+3) : glue sides i=0 := by
    rw [hGlue]
    have he : cutWord z (p+1) 2 (by omega) i=z ⟨a+2,by omega⟩ := by
      have choices : i.val=a ∨ i.val=a+1 ∨ i.val=a+2 ∨ i.val=a+3 := by omega
      rcases choices with hh|hh|hh|hh
      · have h : i=⟨a,by omega⟩ := Fin.ext hh
        rw [h]
        simpa [cutWord,p,show a < a+1+1 by omega] using h0.trans h1
      · have h : i=⟨a+1,by omega⟩ := Fin.ext hh
        rw [h]
        simpa [cutWord,p,show a+1 < a+1+1 by omega] using h1
      · have h : i=⟨a+2,by omega⟩ := Fin.ext hh
        rw [h]
        have hde : z ⟨a+4,by omega⟩=z ⟨a+2,by omega⟩ := h3.symm.trans h2.symm
        simpa [cutWord,p] using hde
      · have h : i=⟨a+3,by omega⟩ := Fin.ext hh
        rw [h]
        have hde : z ⟨a+5,by omega⟩=z ⟨a+2,by omega⟩ := h4.symm.trans (h3.symm.trans h2.symm)
        simpa [cutWord,p,Nat.add_assoc] using hde
    rw [he]
    have h (b : Fin 2) : b+b=0 := by fin_cases b <;> decide
    exact h _
  have leftEq : (Fin.last p).castAdd (q+1)=cut₀.succ := Fin.ext rfl
  have rightEq : (0 : Fin (q+1)).natAdd (p+1)=cut₁.succ := Fin.ext rfl
  have zL : glue sides cut₀.succ=0 := same _ (by change a ≤ a+1; omega) (by change a+1 ≤ a+3; omega)
  have zR : glue sides cut₁.succ=0 := same _ (by change a ≤ a+2; omega) (by change a+2 ≤ a+3; omega)
  have q0 : glue sides cut₀.castSucc=0 := same _ (by change a ≤ a; omega) (by change a ≤ a+3; omega)
  have q1 : glue sides cut₁.castSucc=0 := zL
  have q2 : glue sides cut₂.castSucc=0 := zR
  have q3 : glue sides cut₂.succ=0 := same _ (by change a ≤ a+3; omega) (by change a+3 ≤ a+3; omega)
  apply double_guarded_long_interior sides hd hd4 (further.symm ▸ hJ)
    (by dsimp [p,q]; omega) (by
      have he : (p+1)+(q+1)+2=m+1 := by omega
      simpa only [he,further] using hBudget)
  · simpa only [←leftEq, glue, Fin.append_left] using zL
  · simpa only [←rightEq, glue, Fin.append_right] using zR
  · rw [leftEq]
    exact flat_guard _ cut₀ cut₁ rfl (q0.trans zL.symm) (q1.trans zR.symm)
  · rw [rightEq]
    exact flat_guard _ cut₁ cut₂ rfl (q1.trans zR.symm) (q2.trans q3.symm)

theorem r5_radius_four_four_jumps_from26 {n : ℕ} (y : Word n) (hJ : jumps y=4) (hn : 26 ≤ n) :
    ExactDiagonalStep 4 y := by
  apply r5_radius_four_double_guarded y (by decide) rfl (by omega) (by omega)
  intro D hD
  rw [hJ] at hD ⊢
  interval_cases D <;> norm_num <;> omega

theorem r5_radius_four_five_jumps_from31 {n : ℕ} (y : Word n) (hJ : jumps y=5) (hn : 31 ≤ n) :
    ExactDiagonalStep 4 y := by
  apply r5_radius_four_double_guarded y (by decide) rfl (by omega) (by omega)
  intro D hD
  rw [hJ] at hD ⊢
  interval_cases D <;> norm_num <;> omega

end ThirdDiagonal

namespace R5Endpoint.RunCounts.Deletion

private def flatMarks {m : ℕ} (y : Word (m+1)) (a b : Fin (m+1)) : Finset (Fin (m+1)) :=
  (leftChanges y∪rightChanges y)∪{a,b}

private def flatPairCharge {m : ℕ} (y : Word (m+1)) (a b : Fin (m+1)) : Nat :=
  (flatMarks y a b).card.choose 2 -
    ((flatMarks y a b).card-((twoChangeSites y).card+2)).choose 2

private theorem flat_isolated_loss {m : ℕ}
    (y : Word (m+1)) (hJ : 4 ≤ jumps y)
    (a b : Fin (m+1)) (ha : a∉twoChangeSites y) (hb : b∉twoChangeSites y) :
    (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=2 ∧ jumps x=4 ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤5).card ≤ flatPairCharge y a b := by
  classical
  let S := flatMarks y a b
  let Q := (twoChangeSites y)∪{a,b}
  let pairs := (S.powersetCard 2).filter fun P => ∃ i∈P, i∈Q
  let B (P : Finset (Fin (m+1))) := pinned 2 P
  have hQ : Q⊆S := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mp hi).1)
    · exact mem_union_right _ hi
  have hQcap : Q.card ≤ (twoChangeSites y).card+2 := by
    refine (card_union_le (twoChangeSites y) ({a,b} : Finset (Fin (m+1)))).trans ?_
    have pair := card_insert_le a ({b} : Finset (Fin (m+1)))
    simp only [card_singleton] at pair
    omega
  have inc : (univ.filter fun x : Word (m+1) =>
      x 0=0 ∧ hammingDist x (fun _=>0)=2 ∧ jumps x=4 ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤5) ⊆ pairs.biUnion B := by
    intro x hx
    obtain ⟨_,_,hW,hJx,hf⟩ := mem_filter.mp hx
    obtain ⟨i,hi,hxi⟩ :=
      HighMarkedShell.failed_guard_hits_critical (r:=2) x y hJ hJx hW a b hf
    let T := S.filter fun j => x j≠0
    have hMarks : 2 ≤ T.card :=
      HighMarkedShell.failed_guard_needs_two_marks (r:=2) x y hJ hJx a b ha hb hf
    have hiQ : i∈Q := hi
    have hiT : i∈T := mem_filter.mpr ⟨hQ hiQ,hxi⟩
    have hRest : 0<(T.erase i).card := by
      rw [card_erase_of_mem hiT]
      exact Nat.sub_pos_of_lt hMarks
    obtain ⟨j,hj⟩ := card_pos.mp hRest
    have hji := (mem_erase.mp hj).1
    obtain ⟨hjS,hxj⟩ := mem_filter.mp (mem_erase.mp hj).2
    let P : Finset (Fin (m+1)) := {i,j}
    have hP : P.card=2 := card_pair hji.symm
    have sub : P⊆S := by simp [P,Finset.insert_subset_iff,hQ hiQ,hjS]
    have hPin : x∈B P := by
      refine mem_filter.mpr ⟨mem_univ _,hW,?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact hxi
      · exact mem_singleton.mp hk ▸ hxj
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub,hP⟩,⟨i,by simp [P],hiQ⟩⟩,hPin⟩
  have hB (P : Finset (Fin (m+1))) (hp : P∈pairs) : (B P).card ≤ 1 := by
    have h := pinned_card (w:=2) P
    rw [(mem_powersetCard.mp (mem_filter.mp hp).1).2] at h
    simpa [B] using h
  have hPairs : pairs.card ≤ flatPairCharge y a b := by
    have count : pairs.card = S.card.choose 2 - (S.card-Q.card).choose 2 := by
      convert HighMarkedShell.card_pairs_hitting S Q hQ using 1
      congr 1
      ext P
      simp [pairs]
    rw [count]
    exact Nat.sub_le_sub_left
      (Nat.choose_le_choose 2 (Nat.sub_le_sub_left hQcap S.card)) _
  exact (card_le_card inc).trans ((card_biUnion_le_card_mul pairs B 1 hB).trans
    (by simpa using hPairs))

theorem four_guarded_shell {m r : ℕ} (y : Word (m+1))
    (hr2 : r=2) (hJ : 4 ≤ jumps y) (hJ' : jumps y ≤ 5)
    (hLen : (if jumps y=4 then 22 else 26) ≤ m+3)
    (a b : Fin (m+1)) (za : y a=0) (zb : y b=0)
    (ha : a∉twoChangeSites y) (hb : b∉twoChangeSites y)
    :
    (m+1-r-2).choose r ≤ (univ.filter fun x : Word (m+1) =>
      hammingDist x y ≤ r ∧ 2*r+1 < jumps x + (if x a=0 ∧ x b=0 then 2 else 0)).card := by
  classical
  have hr : 2 ≤ r := by omega
  have hRoom : 22 ≤ m+3 := (show 22 ≤ (if jumps y=4 then 22 else 26) by split <;> omega).trans hLen
  let C := (m+1-r-2).choose r
  let P := (m+1-r-2).choose (r-1)
  let K := (m+1-2).choose (r-2)
  let W (x : Word (m+1)) := hammingDist x (fun _=>0)
  let bonus (x : Word (m+1)) : ℕ := if x a=0 ∧ x b=0 then 2 else 0
  let E : Word (m+1) ≃ Word (m+1) :=
    ⟨fun e i=>e i+y i, fun x i=>x i-y i,
      by intro x; funext i; simp, by intro x; funext i; simp⟩
  let S := flatMarks y a b
  let D := (twoChangeSites y).card
  let M := S.card
  let L := flatPairCharge y a b
  let Q := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x=2*r
  let A := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x+2=2*r
  let I := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r-1 ∧ jumps x+2=2*r
  let good (x : Word (m+1)) : Prop := 2*r+1 < jumps (E x)+bonus (E x)
  let clean (x : Word (m+1)) : Prop := ∀ i∈S, x i=0
  let G := Q.filter good
  let U := A.filter clean
  let V := I.filter clean
  have hP := Nat.choose_le_choose (r-1) (show m+1-r-2 ≤ m+1-r-1 by omega)
  have hQ : Q.card=C+P := by
    have hx := card_project_run_class m (m+1-r) r (r+1) r 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
    have hsets : Q = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=(r+1)+r) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx]
    simp only [Nat.add_sub_cancel,Nat.choose_self,Nat.mul_one,C,P]
    have he := Nat.choose_succ_succ (m+1-r-2) (r-1)
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,show m+1-r-2+1=m+1-r-1 by omega,
      show r-1+1=r by omega] at he
    exact he.trans (Nat.add_comm _ _)
  have hA : (r-1)*P ≤ A.card := by
    have hx := card_project_run_class m (m+1-r) r r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : A = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [A,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,show r-1-1=r-2 by omega,
      show (r-1).choose (r-2)=r-1 by
        simpa only [show r-2+1=r-1 by omega] using Nat.choose_succ_self_right (r-2)]
    rw [Nat.mul_comm (r-1) P]
    exact Nat.mul_le_mul_right (r-1) hP
  have hI : P ≤ I.card := by
    have hx := card_project_run_class m (m+1-(r-1)) (r-1) r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : I = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r-1 ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [I,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,Nat.choose_self,Nat.mul_one]
    exact Nat.choose_le_choose _ (by omega)

  have hOuter : C+P ≤ G.card+L := by
    have hLoss := flat_isolated_loss y hJ a b ha hb
    subst r
    have ht := card_filter_add_card_filter_not (s:=Q) good
    change G.card + (Q.filter fun x => ¬good x).card = Q.card at ht
    have he : (Q.filter fun x => ¬good x) =
      univ.filter (fun x : Word (m+1) => x 0=0 ∧ W x=2 ∧ jumps x=4 ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0)≤5) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and,good,E,Equiv.coe_fn_mk,bonus,za,zb,add_zero,not_lt]
      tauto
    rw [he,hQ] at ht
    dsimp only [W] at ht
    change _ ≤ L at hLoss
    omega
  have hAdjacent (i : Fin (m+1)) :
      (A.filter fun x => x i≠0).card ≤ 2*K+(if 3 ≤ r then m*(m+1-3).choose (r-3) else 0) := by
    simpa only [A,filter_filter,and_assoc,W,K] using adjacent_layer_one_mark i hr
  have hInner (i : Fin (m+1)) : (I.filter fun x => x i≠0).card≤(m+1-1).choose (r-2) := by
    have hpin := pinned_card (w:=r-1) ({i} : Finset (Fin (m+1)))
    rw [card_singleton,if_pos (show 1 ≤ r-1 by omega),show r-1-1=r-2 by omega] at hpin
    refine (card_le_card ?_).trans hpin
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2.1,
      fun j hj => mem_singleton.mp hj ▸ hi⟩
  have hPay : C ≤ G.card+U.card+V.card := by
    subst r
    have ha' := unmarked_layer A S 2 (fun i _ => by
      have hi := hAdjacent i
      simpa [K] using hi)
    have hi' := unmarked_layer I S 1 (fun i _ => by simpa using hInner i)
    change A.card ≤ U.card+S.card*2 at ha'
    change I.card ≤ V.card+S.card*1 at hi'
    have hA' : P ≤ A.card := by simpa using hA
    have hCap : M ≤ 2*jumps y+2-D := guarded_mark_card y a b
    have hD : D ≤ jumps y-1 := double_card_bound y (by omega)
    have hCost : L+3*M ≤ 3*P := by
      have hPval : P=m+3-6 := by
        change (m+1-2-2).choose 1 = _
        rw [Nat.choose_one_right]
        omega
      rw [hPval]
      change M.choose 2-(M-(D+2)).choose 2+3*M ≤ _
      exact R5FourFlat.pair_budget (m+3) (jumps y) D M hJ hJ' hD hCap hLen
    change A.card ≤ U.card+M*2 at ha'
    change I.card ≤ V.card+M*1 at hi'
    omega
  have hGU : Disjoint G U := by
    apply disjoint_left.mpr
    intro x hg hu
    have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.2
    have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.2
    omega
  have hGUV : Disjoint (G∪U) V := by
    apply disjoint_left.mpr
    intro x hgu hv
    have hv' := (mem_filter.mp (mem_filter.mp hv).1).2.2.1
    rcases mem_union.mp hgu with hg|hu
    · have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.1
      omega
    · have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.1
      omega
  have ht (x : Word (m+1)) (hx : clean x) (hj : jumps x+2=2*r) : good x := by
    have hmain := add_unmarked_jumps y x (fun i hi => hx i (mem_union_left _ hi))
    have hxa : x a=0 := hx a (by simp [S,flatMarks])
    have hxb : x b=0 := hx b (by simp [S,flatMarks])
    change 2*r+1 < jumps (E x)+bonus (E x)
    change jumps (E x)=_ at hmain
    have ha' : E x a=0 := by simp [E,hxa,za]
    have hb' : E x b=0 := by simp [E,hxb,zb]
    simp only [bonus,ha',hb',true_and,if_true]
    omega
  rw [←card_union_of_disjoint hGU,←card_union_of_disjoint hGUV] at hPay
  apply hPay.trans
  refine card_le_card_of_injOn E (fun x hx => ?_) E.injective.injOn
  have h : W x ≤ r ∧ good x := by
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hg|hu
      · have hg' := mem_filter.mp hg
        exact ⟨(mem_filter.mp hg'.1).2.2.1.le,hg'.2⟩
      · have hu' := mem_filter.mp hu
        obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hu'.1
        exact ⟨hw.le,ht x hu'.2 hj⟩
    · have hv := mem_filter.mp hx
      obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hv.1
      exact ⟨by rw [hw]; omega,ht x hv.2 hj⟩
  have he := hammingDist_comp (x:=x) (y:=fun _ => (0:Fin 2))
    (fun i b => b+y i) (fun _ _ _ h => add_right_cancel h)
  have hdist : hammingDist (E x) y = W x := by
    simpa only [E,Equiv.coe_fn_mk,W,zero_add] using he
  exact mem_filter.mpr ⟨mem_univ _,hdist ▸ h.1,h.2⟩


private theorem four_guarded_interior {p q d : ℕ} (y : Sides p q)
    (hd4 : d=4) (hJ : 4 ≤ jumps (glue y)) (hJ' : jumps (glue y)≤5)
    (hN : (if jumps (glue y)=4 then 22 else 26)≤(p+1)+(q+1)+2)
    (za : y.1 (Fin.last p)=0) (zb : y.2 0=0) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤
    outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hRoom : d≤(p+1)+(q+1) := by split at hN <;> omega
  let E : Sides p q ≃ Word ((p+1)+(q+1)) := appendChoice (p+1) (q+1)
  let a := (Fin.last p).castAdd (q+1)
  let b := (0 : Fin (q+1)).natAdd (p+1)
  have hza : glue y a=0 := by simpa [glue,a] using za
  have hzb : glue y b=0 := by simpa [glue,b] using zb
  let seamEdge : Fin (p+1+q) := ⟨p,by omega⟩
  have haEq : seamEdge.castSucc=a := Fin.ext rfl
  have hbEq : seamEdge.succ=b := Fin.ext rfl
  have hf : glue y seamEdge.castSucc=glue y seamEdge.succ := by rw [haEq,hbEq,hza,hzb]
  have ha : a ∉ twoChangeSites (m:=p+1+q) (glue y) := by
    intro h
    have he : seamEdge.castSucc ∈ rightChanges (m:=p+1+q) (glue y) := by
      rw [haEq]
      exact (mem_inter.mp h).2
    exact ((mem_rightChanges (m:=p+1+q) (glue y) seamEdge).mp he) hf
  have hb : b ∉ twoChangeSites (m:=p+1+q) (glue y) := by
    intro h
    have he : seamEdge.succ ∈ leftChanges (m:=p+1+q) (glue y) := by
      rw [hbEq]
      exact (mem_inter.mp h).1
    exact ((mem_leftChanges (m:=p+1+q) (glue y) seamEdge).mp he) hf
  have h := four_guarded_shell (m:=p+1+q) (r:=d-2) (glue y)
    (by omega) hJ hJ' (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hN)
    a b hza hzb ha hb

  rw [show p+1+q+1-(d-2)-2=((p+1)+(q+1))-d by omega] at h
  have hR : (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
    apply h.trans
    rw [card_filter]
    let counted (i : Word ((p+1)+(q+1))) : ℕ :=
      if hammingDist i (glue y)≤d-2 ∧ 2*(d-2)+1 < jumps i+(if i a=0 ∧ i b=0 then 2 else 0)
      then 1 else 0
    change (∑ i, counted i) ≤ _
    rw [← E.sum_comp counted]
    unfold interiorResidual
    apply sum_le_sum
    intro x _
    change (if hammingDist (glue x) (glue y)≤d-2 ∧
        2*(d-2)+1 < jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
      then 1 else 0) ≤ _
    by_cases hx : hammingDist (glue x) (glue y)≤d-2 ∧
        2*(d-2)+1 < jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
    · rw [if_pos hx]
      have hhpost := hx.2
      simp only [a,b,glue,Fin.append_left,Fin.append_right] at hhpost
      have score := seam_score (x.1 (Fin.last p)) (x.2 0) (jumps (glue x))
        (hammingDist (glue x) (glue y)) (d-2) hx.1 hhpost
      rw [show 2*(d-2)+1=2*d-3 by omega,show d-2+2=d by omega] at score
      exact score.trans (Nat.le_add_right _ _)
    · rw [if_neg hx]
      exact Nat.zero_le _
  exact interior_comparison_of_residual y (by omega) hRoom hR


end R5Endpoint.RunCounts.Deletion
namespace ThirdDiagonal
open _root_.H1Aux.R5Endpoint.InteriorTransfer
private theorem four_equal_of_long {m : ℕ} (y : Word (m+1)) (hlong : 3*(jumps y+1)< m+1) :
    ∃ a : ℕ, ∃ ha : a+3 < m+1, ∀ i : Fin 3,
      y ⟨a+i.val,by have := i.isLt; omega⟩ = y ⟨a+i.val+1,by have := i.isLt; omega⟩ := by
  classical
  by_contra! h
  have pick (a : Fin (m/3)) : ∃ b : Fin m, b∈changeEdges y ∧ 3*a.val ≤ b.val ∧ b.val < 3*a.val+3 := by
    have ha := a.isLt
    obtain ⟨j,hj⟩ := h (3*a.val) (by omega)
    have hlt := j.isLt
    refine ⟨⟨3*a.val+j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,?_⟩
    change 3*a.val ≤ 3*a.val+j.val ∧ 3*a.val+j.val < 3*a.val+3
    omega
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b e
    have E := congrArg Fin.val e
    have ha := (hf a).2
    have hb := (hf b).2
    exact Fin.ext (by omega)
  have hs : univ.image f ⊆ changeEdges y := by
    rintro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact (hf a).1
  have hc := card_le_card hs
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,changeEdges_card] at hc
  omega

theorem r5_radius_four_four_flat {n : ℕ} (y : Word n)
    (hJ : 4 ≤ jumps y) (hJ' : jumps y ≤ 5)
    (hN : (if jumps y=4 then 22 else 26)≤n) : ExactDiagonalStep 4 y := by
  have long : 3*(jumps y+1)<n := by split at hN <;> omega
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨a,hA,hs⟩ := four_equal_of_long y long
  let p := a
  let q := m-(a+3)
  have hn : m+1=(p+1)+2+(q+1) := by dsimp [p,q]; omega
  let z : Word ((p+1)+2+(q+1)) := fun i => y (i.cast hn.symm)
  have eq (t : Fin 3) :
      z ⟨a+t.val,by have := t.isLt; omega⟩ = z ⟨a+t.val+1,by have := t.isLt; omega⟩ := hs t
  have h0 := eq ⟨0,by decide⟩
  have h1 := eq ⟨1,by decide⟩
  have h2 := eq ⟨2,by decide⟩
  have hp : z ⟨p+1,by omega⟩=z ⟨p+2,by omega⟩ := h1
  apply exact_step_cast hn y
  refine exact_from_cut (a:=(p+1)+1+(q+1)) (b:=(p+1)+(q+1))
    z ⟨p+1,by omega⟩ ⟨p+2,by omega⟩ rfl hp (by omega) (by omega) ?_
  apply extend_pair (k:=5) (k':=3) (d:=4) z hp
  intro sides hGlue
  let v : Word ((p+1)+(q+1)) := cutWord z (p+1) 2 (by omega)
  have hv := FlatPairSelection.trim_count z hp
  have hflat : z ⟨p,by omega⟩=z ⟨p+1,by omega⟩ := h0
  have htrim : jumps z = jumps v := by
    change jumps z = jumps v + _ at hv
    simpa only [hflat,ne_eq,not_true_eq_false,false_and,if_false,Nat.add_zero] using hv
  have hZ : jumps z=jumps y := jumps_cast hn.symm y
  have further : jumps (glue sides)=jumps y := by
    rw [←hZ,htrim,funext hGlue]
    unfold jumps
    have preserve (b c t : Fin 2) : b+t≠c+t ↔ b≠c := by simp
    simp only [preserve]
    rfl
  have complement (b : Fin 2) : b+b=0 := by fin_cases b <;> decide
  have hLeft : glue sides ((Fin.last p).castAdd (q+1))=0 := by
    rw [hGlue]
    have he : cutWord z (p+1) 2 (by omega) ((Fin.last p).castAdd (q+1)) =
        z ⟨p+1,by omega⟩ := by
      simpa [cutWord] using hflat
    rw [he]
    exact complement _
  have hRight : glue sides ((0 : Fin (q+1)).natAdd (p+1))=0 := by
    rw [hGlue]
    have he : cutWord z (p+1) 2 (by omega) ((0 : Fin (q+1)).natAdd (p+1)) =
        z ⟨p+1,by omega⟩ := by
      have e : z ⟨p+1+2,by omega⟩=z ⟨p+1,by omega⟩ := h2.symm.trans hp.symm
      simpa [cutWord] using e
    rw [he]
    exact complement _
  have comparison := four_guarded_interior (d:=4) sides rfl (further.symm ▸ hJ)
    (further.symm ▸ hJ') (by
      rw [further,show (p+1)+(q+1)+2=m+1 by dsimp [p,q]; omega]
      exact hN) (by simpa [glue] using hLeft) (by simpa [glue] using hRight)
  exact comparison

end ThirdDiagonal

namespace R5Endpoint.RunCounts.Deletion
theorem radius_five_guarded_shell {m r : ℕ} (y : Word (m+1))
    (hr3 : r=3) (hJ : 2 ≤ jumps y) (hJ' : jumps y ≤ 3)
    (hLen : (if jumps y=2 then 29 else 39) ≤ m+1)
    (a b : Fin (m+1)) (za : y a=0) (zb : y b=0)
    (ha : a∉leftChanges y∪rightChanges y) (hb : b∉leftChanges y∪rightChanges y)
    :
    (m+1-r-2).choose r ≤ (univ.filter fun x : Word (m+1) =>
      hammingDist x y ≤ r ∧ 2*r+1 < jumps x + (if x a=0 ∧ x b=0 then 2 else 0)).card := by
  classical
  have hr : 2 ≤ r := by omega
  have room : 29 ≤ m+1 := (by split <;> omega : 29 ≤ (if jumps y=2 then 29 else 39)).trans hLen
  let C := (m+1-r-2).choose r
  let P := (m+1-r-2).choose (r-1)
  let K := (m+1-2).choose (r-2)
  let W (x : Word (m+1)) := hammingDist x (fun _=>0)
  let bonus (x : Word (m+1)) : ℕ := if x a=0 ∧ x b=0 then 2 else 0
  let E : Word (m+1) ≃ Word (m+1) :=
    ⟨fun e i=>e i+y i, fun x i=>x i-y i,
      by intro x; funext i; simp, by intro x; funext i; simp⟩
  let S := (leftChanges y∪rightChanges y)∪{a,b}
  let D := (twoChangeSites y).card
  let M := LowTransition.markCap (jumps y) D
  let L := 2*jumps y+2-2*D
  have hD : D ≤ jumps y-1 := double_card_bound y hJ
  let Q := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x=2*r
  let A := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x+2=2*r
  let I := univ.filter fun x : Word (m+1) => x 0=0 ∧ W x=r-1 ∧ jumps x+2=2*r
  let good (x : Word (m+1)) : Prop := 2*r+1 < jumps (E x)+bonus (E x)
  let clean (x : Word (m+1)) : Prop := ∀ i∈S, x i=0
  let G := Q.filter good
  let U := A.filter clean
  let V := I.filter clean
  have hP := Nat.choose_le_choose (r-1) (show m+1-r-2 ≤ m+1-r-1 by omega)
  have hQ : Q.card=C+P := by
    have hx := card_project_run_class m (m+1-r) r (r+1) r 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
    have hsets : Q = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=(r+1)+r) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx]
    simp only [Nat.add_sub_cancel,Nat.choose_self,Nat.mul_one,C,P]
    have he := Nat.choose_succ_succ (m+1-r-2) (r-1)
    rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,show m+1-r-2+1=m+1-r-1 by omega,
      show r-1+1=r by omega] at he
    exact he.trans (Nat.add_comm _ _)
  have hA : (r-1)*P ≤ A.card := by
    have hx := card_project_run_class m (m+1-r) r r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : A = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [A,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,show r-1-1=r-2 by omega,
      show (r-1).choose (r-2)=r-1 by
        simpa only [show r-2+1=r-1 by omega] using Nat.choose_succ_self_right (r-2)]
    rw [Nat.mul_comm (r-1) P]
    exact Nat.mul_le_mul_right (r-1) hP
  have hI : P ≤ I.card := by
    have hx := card_project_run_class m (m+1-(r-1)) (r-1) r (r-1) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    have hsets : I = (univ.filter fun x : Word (m+1) =>
        x 0=0 ∧ W x=r-1 ∧ jumps x+1=r+(r-1)) := by
      ext x
      simp only [I,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => and_congr_right (fun _ => ⟨by omega,by omega⟩))
    rw [hsets,hx,Nat.choose_self,Nat.mul_one]
    exact Nat.choose_le_choose _ (by omega)
  have hS : S.card ≤ M := guarded_mark_card y a b
  have hOuter : C+P ≤ G.card+D*P+L.choose 2*K := by
    have hLoss := tight_low_transition_isolated_loss hr (by omega) y (by omega) a b ha hb
    have ht := card_filter_add_card_filter_not (s:=Q) good
    change G.card + (Q.filter fun x => ¬good x).card = Q.card at ht
    have he : (Q.filter fun x => ¬good x) =
      univ.filter (fun x : Word (m+1) => x 0=0 ∧ W x=r ∧ jumps x=2*r ∧
        jumps (fun i => x i+y i)+(if x a=0 ∧ x b=0 then 2 else 0) ≤ 2*r+1) := by
      ext x
      simp only [Q,mem_filter,mem_univ,true_and,good,E,Equiv.coe_fn_mk,bonus,za,zb,add_zero,not_lt]
      tauto
    rw [he,hQ] at ht
    dsimp only [W] at ht
    change _ ≤ D*P+L.choose 2*K at hLoss
    omega
  have hAdjacent (i : Fin (m+1)) :
      (A.filter fun x => x i≠0).card ≤ 2*K+(if 3 ≤ r then m*(m+1-3).choose (r-3) else 0) := by
    simpa only [A,filter_filter,and_assoc,W,K] using adjacent_layer_one_mark i hr
  have hInner (i : Fin (m+1)) : (I.filter fun x => x i≠0).card ≤ (m+1-1).choose (r-2) := by
    have hpin := pinned_card (w:=r-1) ({i} : Finset (Fin (m+1)))
    rw [card_singleton,if_pos (show 1 ≤ r-1 by omega),show r-1-1=r-2 by omega] at hpin
    refine (card_le_card ?_).trans hpin
    intro x hx
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.2.1,
      fun j hj => mem_singleton.mp hj ▸ hi⟩
  have hPay : C ≤ G.card+U.card+V.card := by
    subst r
    have hAdj (i : Fin (m+1)) :
        (A.filter fun x => x i≠0).card ≤ 3*(m+1)-5 := by
      have h := hAdjacent i
      have he : 3*(m+1)-5=2*(m+1-2)+m := by omega
      simpa [K,he] using h
    have hIn (i : Fin (m+1)) : (I.filter fun x => x i≠0).card ≤ m := by
      simpa using hInner i
    have ha' := unmarked_layer A S (3*(m+1)-5) (fun i _ => hAdj i)
    have hi' := unmarked_layer I S m (fun i _ => hIn i)
    change A.card ≤ U.card+S.card*(3*(m+1)-5) at ha'
    change I.card ≤ V.card+S.card*m at hi'
    have hA' : 2*P ≤ A.card := by simpa using hA
    have hCost : L.choose 2*K+M*(3*(m+1)-5)+M*m ≤ (4-D)*P := by
      rw [Nat.add_assoc, ← Nat.mul_add, show 3*(m+1)-5+m=4*(m+1)-6 by omega]
      simpa [L,K,M,P,LowTransition.markCap, Nat.sub_sub] using
        R5RadiusFive.mark_budget (m+1) (jumps y) D hJ hJ' hD hLen
    have hsum : (4-D)*P+D*P=4*P := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show D ≤ 4 by omega)]
    have hSA := Nat.mul_le_mul_right (3*(m+1)-5) hS
    have hSI := Nat.mul_le_mul_right m hS
    omega
  have hGU : Disjoint G U := by
    apply disjoint_left.mpr
    intro x hg hu
    have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.2
    have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.2
    omega
  have hGUV : Disjoint (G∪U) V := by
    apply disjoint_left.mpr
    intro x hgu hv
    have hv' := (mem_filter.mp (mem_filter.mp hv).1).2.2.1
    rcases mem_union.mp hgu with hg|hu
    · have hg' := (mem_filter.mp (mem_filter.mp hg).1).2.2.1
      omega
    · have hu' := (mem_filter.mp (mem_filter.mp hu).1).2.2.1
      omega
  have ht (x : Word (m+1)) (hx : clean x) (hj : jumps x+2=2*r) : good x := by
    have hmain := add_unmarked_jumps y x (fun i hi => hx i (mem_union_left _ hi))
    have hxa : x a=0 := hx a (by simp [S])
    have hxb : x b=0 := hx b (by simp [S])
    change 2*r+1 < jumps (E x)+bonus (E x)
    change jumps (E x)=_ at hmain
    have ha' : E x a=0 := by simp [E,hxa,za]
    have hb' : E x b=0 := by simp [E,hxb,zb]
    simp only [bonus,ha',hb',true_and,if_true]
    omega
  rw [←card_union_of_disjoint hGU,←card_union_of_disjoint hGUV] at hPay
  apply hPay.trans
  refine card_le_card_of_injOn E (fun x hx => ?_) E.injective.injOn
  have h : W x ≤ r ∧ good x := by
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hg|hu
      · have hg' := mem_filter.mp hg
        exact ⟨(mem_filter.mp hg'.1).2.2.1.le,hg'.2⟩
      · have hu' := mem_filter.mp hu
        obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hu'.1
        exact ⟨hw.le,ht x hu'.2 hj⟩
    · have hv := mem_filter.mp hx
      obtain ⟨_,_,hw,hj⟩ := mem_filter.mp hv.1
      exact ⟨by rw [hw]; omega,ht x hv.2 hj⟩
  have he := hammingDist_comp (x:=x) (y:=fun _ => (0:Fin 2))
    (fun i b => b+y i) (fun _ _ _ h => add_right_cancel h)
  have hdist : hammingDist (E x) y = W x := by
    simpa only [E,Equiv.coe_fn_mk,W,zero_add] using he
  exact mem_filter.mpr ⟨mem_univ _,hdist ▸ h.1,h.2⟩

private theorem radius_five_long_interior {p q d : ℕ} (y : Sides p q)
    (hd : 4 ≤ d) (hd5 : d=5) (hJ : 2 ≤ jumps (glue y)) (hJ' : jumps (glue y) ≤ 3)
    (hN : (if jumps (glue y)=2 then 31 else 41) ≤ (p+1)+(q+1)+2)
    (za : y.1 (Fin.last p)=0) (zb : y.2 0=0)
    (ha : (Fin.last p).castAdd (q+1) ∉ leftChanges (m:=p+1+q) (glue y)∪rightChanges (m:=p+1+q) (glue y))
    (hb : (0 : Fin (q+1)).natAdd (p+1) ∉ leftChanges (m:=p+1+q) (glue y)∪rightChanges (m:=p+1+q) (glue y)) :
    outsideBall ((p+1)+1+(q+1)) (2*d-3) d (insertOne y false) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (glue y) +
      outsideBall ((p+1)+2+(q+1)) (2*d-3) d (fun _=>0) ≤ outsideBall ((p+1)+2+(q+1)) (2*d-3) d (insertTwo y false false) +
      outsideBall ((p+1)+1+(q+1)) (2*d-3) d (fun _=>0) +
      outsideBall ((p+1)+(q+1)) (2*(d-1)-3) (d-1) (fun _=>0) := by
  have hRoom : d ≤ (p+1)+(q+1) := by split at hN <;> omega
  let E : Sides p q ≃ Word ((p+1)+(q+1)) := appendChoice (p+1) (q+1)
  let a := (Fin.last p).castAdd (q+1)
  let b := (0 : Fin (q+1)).natAdd (p+1)
  have hza : glue y a=0 := by simpa [glue,a] using za
  have hzb : glue y b=0 := by simpa [glue,b] using zb
  have h := radius_five_guarded_shell (m:=p+1+q) (r:=d-2) (glue y)
    (by omega) hJ hJ' (by split at hN <;> simp_all <;> omega) a b hza hzb ha hb

  rw [show p+1+q+1-(d-2)-2=((p+1)+(q+1))-d by omega] at h
  have hR : (((p+1)+(q+1))-d).choose (d-2) ≤ interiorResidual y (2*d-3) d := by
    apply h.trans
    rw [card_filter]
    let counted (i : Word ((p+1)+(q+1))) : ℕ :=
      if hammingDist i (glue y) ≤ d-2 ∧ 2*(d-2)+1 < jumps i+(if i a=0 ∧ i b=0 then 2 else 0)
      then 1 else 0
    change (∑ i, counted i) ≤ _
    rw [← E.sum_comp counted]
    unfold interiorResidual
    apply sum_le_sum
    intro x _
    change (if hammingDist (glue x) (glue y) ≤ d-2 ∧
        2*(d-2)+1 < jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
      then 1 else 0) ≤ _
    by_cases hx : hammingDist (glue x) (glue y) ≤ d-2 ∧
        2*(d-2)+1 < jumps (glue x)+(if glue x a=0 ∧ glue x b=0 then 2 else 0)
    · rw [if_pos hx]
      have hhpost := hx.2
      simp only [a,b,glue,Fin.append_left,Fin.append_right] at hhpost
      have score := seam_score (x.1 (Fin.last p)) (x.2 0) (jumps (glue x))
        (hammingDist (glue x) (glue y)) (d-2) hx.1 hhpost
      rw [show 2*(d-2)+1=2*d-3 by omega,show d-2+2=d by omega] at score
      exact score.trans (Nat.le_add_right _ _)
    · rw [if_neg hx]
      exact Nat.zero_le _
  exact interior_comparison_of_residual y (by omega) hRoom hR
end R5Endpoint.RunCounts.Deletion
namespace ThirdDiagonal
open _root_.H1Aux.R5Endpoint.InteriorTransfer
theorem r5_radius_five_low_jumps_long {n d : ℕ} (y : Word n) (hd : 4 ≤ d)
    (hd5 : d=5) (hJ : 2 ≤ jumps y) (hJ' : jumps y ≤ 3)
    (hN : (if jumps y=2 then 31 else 41) ≤ n) : ExactDiagonalStep d y := by
  have hLong : 5*(jumps y+1) < n := by split at hN <;> omega
  have hn0 : 0 < n := by omega
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨a,hA,hs⟩ := six_equal_of_long y hLong
  let p := a+1
  let q := m-(a+4)
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hn : m+1=(p+1)+2+(q+1) := by dsimp [p,q]; omega
  let z : Word ((p+1)+2+(q+1)) := fun i => y (i.cast hn.symm)
  have eq (t : Fin 5) :
      z ⟨a+t.val,by have := t.isLt; omega⟩ = z ⟨a+t.val+1,by have := t.isLt; omega⟩ := hs t
  have h0 := eq ⟨0,by decide⟩
  have h1 := eq ⟨1,by decide⟩
  have h2 := eq ⟨2,by decide⟩
  have h3 := eq ⟨3,by decide⟩
  have h4 := eq ⟨4,by decide⟩
  have hp : z ⟨p+1,by omega⟩=z ⟨p+2,by omega⟩ := h2
  apply exact_step_cast hn y
  refine exact_from_cut (a:=(p+1)+1+(q+1)) (b:=(p+1)+(q+1))
    z ⟨p+1,by omega⟩ ⟨p+2,by omega⟩ rfl hp (by omega) (by omega) ?_
  apply extend_pair (k:=2*d-3) (k':=2*(d-1)-3) (d:=d) z hp
  intro sides hGlue
  let v : Word ((p+1)+(q+1)) := cutWord z (p+1) 2 (by omega)
  have hv := FlatPairSelection.trim_count z hp
  have hflat : z ⟨p,by omega⟩=z ⟨p+1,by omega⟩ := h1
  have htrim : jumps z = jumps v := by
    change jumps z = jumps v + _ at hv
    simpa only [hflat,ne_eq,not_true_eq_false,false_and,if_false,Nat.add_zero] using hv
  have hZ : jumps z=jumps y := jumps_cast hn.symm y
  have further : jumps (glue sides)=jumps y := by
    rw [←hZ,htrim,funext hGlue]
    unfold jumps
    have preserve (b c t : Fin 2) : b+t≠c+t ↔ b≠c := by simp
    simp only [preserve]
    rfl
  let cut₀ : Fin (p+1+q) := ⟨a,by omega⟩
  let cut₁ : Fin (p+1+q) := ⟨a+1,by omega⟩
  let cut₂ : Fin (p+1+q) := ⟨a+2,by omega⟩
  have same (i : Fin ((p+1)+(q+1))) (hi : a ≤ i.val) (hj : i.val ≤ a+3) : glue sides i=0 := by
    rw [hGlue]
    have he : cutWord z (p+1) 2 (by omega) i=z ⟨a+2,by omega⟩ := by
      have choices : i.val=a ∨ i.val=a+1 ∨ i.val=a+2 ∨ i.val=a+3 := by omega
      rcases choices with hh|hh|hh|hh
      · have h : i=⟨a,by omega⟩ := Fin.ext hh
        rw [h]
        simpa [cutWord,p,show a < a+1+1 by omega] using h0.trans h1
      · have h : i=⟨a+1,by omega⟩ := Fin.ext hh
        rw [h]
        simpa [cutWord,p,show a+1 < a+1+1 by omega] using h1
      · have h : i=⟨a+2,by omega⟩ := Fin.ext hh
        rw [h]
        have hde : z ⟨a+4,by omega⟩=z ⟨a+2,by omega⟩ := h3.symm.trans h2.symm
        simpa [cutWord,p] using hde
      · have h : i=⟨a+3,by omega⟩ := Fin.ext hh
        rw [h]
        have hde : z ⟨a+5,by omega⟩=z ⟨a+2,by omega⟩ := h4.symm.trans (h3.symm.trans h2.symm)
        simpa [cutWord,p,Nat.add_assoc] using hde
    rw [he]
    have h (b : Fin 2) : b+b=0 := by fin_cases b <;> decide
    exact h _
  have leftEq : (Fin.last p).castAdd (q+1)=cut₀.succ := Fin.ext rfl
  have rightEq : (0 : Fin (q+1)).natAdd (p+1)=cut₁.succ := Fin.ext rfl
  have zL : glue sides cut₀.succ=0 := same _ (by change a ≤ a+1; omega) (by change a+1 ≤ a+3; omega)
  have zR : glue sides cut₁.succ=0 := same _ (by change a ≤ a+2; omega) (by change a+2 ≤ a+3; omega)
  have q0 : glue sides cut₀.castSucc=0 := same _ (by change a ≤ a; omega) (by change a ≤ a+3; omega)
  have q1 : glue sides cut₁.castSucc=0 := zL
  have q2 : glue sides cut₂.castSucc=0 := zR
  have q3 : glue sides cut₂.succ=0 := same _ (by change a ≤ a+3; omega) (by change a+3 ≤ a+3; omega)
  apply radius_five_long_interior sides hd hd5 (further.symm ▸ hJ) (further.symm ▸ hJ') (by
    rw [further, show (p+1)+(q+1)+2=m+1 by dsimp [p,q]; omega]
    exact hN)
  · simpa only [←leftEq, glue, Fin.append_left] using zL
  · simpa only [←rightEq, glue, Fin.append_right] using zR
  · rw [leftEq]
    exact flat_guard _ cut₀ cut₁ rfl (q0.trans zL.symm) (q1.trans zR.symm)
  · rw [rightEq]
    exact flat_guard _ cut₁ cut₂ rfl (q1.trans zR.symm) (q2.trans q3.symm)
end ThirdDiagonal
end H1Aux

open OMA.S_mo_491521


namespace ShortCutJ2

abbrev Word (n : ℕ) := Fin n → Fin 2

def runTriples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (n-2)).flatMap fun i =>
    (List.range (n-i-2)).map fun j =>
      (i+1,j+1,n-(i+1)-(j+1))

theorem runTriples_complete (a b c n : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a+b+c=n) :
    (a,b,c) ∈ runTriples n := by
  unfold runTriples
  apply List.mem_flatMap.mpr
  refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  refine ⟨b-1,List.mem_range.mpr (by omega),?_⟩
  rw [show a-1+1=a by omega,show b-1+1=b by omega,show n-a-b=c by omega]

def center (n : ℕ) (r : ℕ × ℕ × ℕ) : Word n :=
  fun i => if r.1 ≤ i.val ∧ i.val < r.1 + r.2.1 then 1 else 0

def trimLongest (r : ℕ × ℕ × ℕ) (t : ℕ) : ℕ × ℕ × ℕ :=
  let (a,b,c) := r
  if b≤a ∧ c≤a then (a-t,b,c)
  else if c≤b then (a,b-t,c)
  else (a,b,c-t)

def startLongest (r : ℕ × ℕ × ℕ) : ℕ :=
  let (a,b,c) := r
  if b≤a ∧ c≤a then 0
  else if c≤b then a
  else a+b

def lengthLongest (r : ℕ × ℕ × ℕ) : ℕ := max r.1 (max r.2.1 r.2.2)

theorem center_trim (a b c n t : ℕ) (hn : a+b+c=n)
    (ht : t≤lengthLongest (a,b,c)) (i : Fin (n-t)) :
    center (n-t) (trimLongest (a,b,c) t) i =
      center n (a,b,c)
        ⟨i.val+(if i.val < startLongest (a,b,c) then 0 else t),by
          have hi := i.isLt
          unfold lengthLongest at ht
          simp only [Prod.fst,Prod.snd] at ht
          have htn : t≤n := by omega
          split <;> omega⟩ := by
  unfold lengthLongest at ht
  simp only [Prod.fst,Prod.snd] at ht
  by_cases ha : b≤a ∧ c≤a
  · simp only [center,trimLongest,startLongest,if_pos ha,Prod.fst,Prod.snd,
      Nat.not_lt_zero,if_false]
    apply if_congr _ rfl rfl
    omega
  · by_cases hb : c≤b
    · simp only [center,trimLongest,startLongest,if_neg ha,if_pos hb,Prod.fst,Prod.snd]
      apply if_congr _ rfl rfl
      by_cases he : i.val < a <;> simp only [he,if_pos,if_false, Nat.add_zero] <;> omega
    · have hcb : b ≤ c := by omega
      have hca : a ≤ c := by omega
      have htc : t ≤ c := by simpa only [max_eq_right hcb,max_eq_right hca] using ht
      simp only [center,trimLongest,startLongest,if_neg ha,if_neg hb,Prod.fst,Prod.snd]
      apply if_congr _ rfl rfl
      change (a ≤ i.val ∧ i.val < a+b) ↔
        (a ≤ i.val+(if i.val < a+b then 0 else t) ∧ i.val+(if i.val < a+b then 0 else t) < a+b)
      by_cases he : i.val < a+b
      · rw [if_pos he,Nat.add_zero]
      · rw [if_neg he]
        exact iff_of_false (fun h => he h.2)
          (fun h => he ((Nat.le_add_right i.val t).trans_lt h.2))


end ShortCutJ2

open ShortCutJ2

namespace ShortCutJ2

theorem longest_start_flat (a b c n : ℕ) (hn : a+b+c=n) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hn' : 11≤n) :
    ∃ i j : Fin n, i.val = startLongest (a,b,c) ∧ j.val=i.val+1 ∧
      center n (a,b,c) i = center n (a,b,c) j := by
  by_cases h₁ : b≤a ∧ c≤a
  · have ha₂ : 2≤a := by omega
    refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,?_,rfl,?_⟩
    · simp [startLongest,h₁]
    · simp [center,show ¬a≤1 by omega,show ¬a≤0 by omega]
  · by_cases h₂ : c≤b
    · have hb₂ : 2≤b := by omega
      refine ⟨⟨a,by omega⟩,⟨a+1,by omega⟩,?_,rfl,?_⟩
      · simp [startLongest,h₁,h₂]
      · simp [center,show a<a+b by omega,show a+1<a+b by omega,show a≤a+1 by omega]
    · have hc₂ : 2≤c := by omega
      refine ⟨⟨a+b,by omega⟩,⟨a+b+1,by omega⟩,?_,rfl,?_⟩
      · simp [startLongest,h₁,h₂]
      · simp [center,show ¬a+b+1<a+b by omega]


end ShortCutJ2

open Finset OMA.S_mo_491521

namespace ShortCutJ2

-- The adjacent-edge identity is from the project's R5 reduction.
private theorem adjacent_sum {m : ℕ} (x : Fin (m+1) → Fin 2) :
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

private def changeEdges {m : ℕ} (y : Word (m+1)) : Finset (Fin m) :=
  univ.filter (fun i => y i.castSucc ≠ y i.succ)

private theorem changeEdges_card {m : ℕ} (y : Word (m+1)) :
    (changeEdges y).card = jumps y := by
  rw [changeEdges,card_filter,adjacent_sum]

private theorem word_eq_of_edges {m : ℕ} (y z : Word (m+1)) (h₀ : y 0=z 0)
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

theorem two_jumps_center {m : ℕ} (y : Word (m+1)) (hy : jumps y=2) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ a+b+c=m+1 ∧
      (∀ i, y i = center (m+1) (a,b,c) i + y 0) := by
  have hcard : (changeEdges y).card=2 := (changeEdges_card y).trans hy
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp hcard
  have ordered : ∃ s t : Fin m, s<t ∧ changeEdges y={s,t} := by
    rcases lt_or_gt_of_ne hst with h|h
    · exact ⟨s,t,h,he⟩
    · exact ⟨t,s,h,he.trans (pair_comm _ _)⟩
  obtain ⟨s,t,hst,he⟩ := ordered
  have hlt : s.val<t.val := hst
  have hs := s.isLt
  have ht := t.isLt
  let a := s.val+1
  let b := t.val-s.val
  let c := m-t.val
  refine ⟨a,b,c,by dsimp [a]; omega,by dsimp [b]; omega,
    by dsimp [c]; omega,by dsimp [a,b,c]; omega,?_⟩
  have heq : y = (fun i => center (m+1) (a,b,c) i + y 0) := by
    apply word_eq_of_edges
    · simp [center,a]
    · intro i
      have hi : (y i.castSucc ≠ y i.succ) ↔ i=s ∨ i=t := by
        have mem : i ∈ changeEdges y ↔ y i.castSucc ≠ y i.succ := by simp [changeEdges]
        rw [←mem,he]
        simp
      rw [hi]
      have hsft (u v : Fin 2) : u+y 0≠v+y 0 ↔ u≠v := by simp
      simp only [hsft, center, Fin.val_castSucc, Fin.val_succ, Prod.fst, Prod.snd, Fin.ext_iff]
      have hat : a+b=t.val+1 := by dsimp [a,b]; omega
      rw [hat]
      dsimp [a]
      split_ifs <;>
        simp [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] <;> omega
  exact fun i => congrFun heq i


end ShortCutJ2

namespace PackedHamming

structure Counts where
  free : Nat
  zero : Nat
  one : Nat

/-- Coefficients of the distance/transition generating polynomial are stored in
base `B`. Increasing a distance shifts by `L` base digits. -/
def encode (B L : Nat) : List Bool → Counts
  | [] => ⟨1,1,1⟩
  | bit :: ys =>
    let tail := encode B L ys
    let A := B ^ L
    let zero := if bit then A*tail.zero else tail.zero
    let one := if bit then tail.one else A*tail.one
    ⟨zero+one,zero+B*one,B*zero+one⟩

def digit (B E z : Nat) : Nat := (z / B ^ E) % B

def count (y : List Bool) (d k : Nat) : Nat :=
  let B := 2 ^ (y.length+1)
  let L := y.length+1
  let z := (encode B L y).free
  (List.range (d+1)).foldl (fun acc u =>
    (List.range (y.length-k)).foldl
      (fun acc off => acc + digit B (L*u+(k+1+off)) z) acc) 0

def triple (a b c : Nat) : List Bool :=
  List.append (List.replicate a false) (List.append (List.replicate b true) (List.replicate c false))

def eraseLongest (a b c t : Nat) : List Bool :=
  if b ≤ a ∧ c ≤ a then triple (a-t) b c
  else if c ≤ b then triple a (b-t) c
  else triple a b (c-t)

def test (a b c : Nat) : Bool :=
  decide (count (eraseLongest a b c 1) 4 5 +
    count (eraseLongest a b c 2) 3 3 +
    (a+b+c-6)*(a+b+c-7)/2 ≤ count (triple a b c) 4 5)

def allTriples (n : Nat) : Bool :=
  (List.range (n-2)).all fun x =>
    (List.range (n-x-2)).all fun y => test (x+1) (y+1) (n-x-2-y)

end PackedHamming

open Finset

namespace PackedHamming

/-- If the total multiplicity is below the base, there is no carry between
the coefficient positions of a sum of powers. -/
theorem digit_sum_powers {α : Type*} (s : Finset α) (f : α → Nat)
    (B e : Nat) (hcount : s.card < B) :
    digit B e (∑ x ∈ s, B ^ f x) = (s.filter (fun x => f x=e)).card := by
  let lo := s.filter (fun x => f x<e)
  let mid := s.filter (fun x => f x=e)
  let hi := s.filter (fun x => e<f x)
  have hpart : (∑ x ∈ s, B ^ f x) =
      (∑ x ∈ lo, B ^ f x) + (∑ x ∈ mid, B ^ f x) + (∑ x ∈ hi, B ^ f x) := by
    have h₁ := sum_filter_add_sum_filter_not s (fun x => f x < e) (fun x => B^f x)
    have h₂ := sum_filter_add_sum_filter_not (s.filter (fun x => ¬f x<e))
      (fun x => f x=e) (fun x => B^f x)
    have hmid : (s.filter (fun x => ¬f x<e)).filter (fun x => f x=e) = mid := by
      ext x
      simp only [mid,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]; exact Nat.lt_irrefl e⟩,h.2⟩⟩
    have hhi : (s.filter (fun x => ¬f x<e)).filter (fun x => f x≠e) = hi := by
      ext x
      simp only [hi,mem_filter]
      exact ⟨fun h => ⟨h.1.1,by have := h.1.2; have := h.2; omega⟩,
        fun h => ⟨⟨h.1,by have := h.2; omega⟩,by have := h.2; omega⟩⟩
    rw [hmid,hhi] at h₂
    rw [Nat.add_assoc, h₂, h₁]
  have hB : 0<B := by omega
  have hLo : (∑ x ∈ lo, B ^ f x) < B ^ e := by
    cases e with
    | zero => simp [lo]
    | succ e =>
      have hmono : (∑ x ∈ lo, B ^ f x) ≤ ∑ _x ∈ lo, B ^ e := by
        apply sum_le_sum
        intro x hx
        exact Nat.pow_le_pow_right hB (by have := (mem_filter.mp hx).2; omega)
      have hcard : lo.card < B := (card_filter_le _ _).trans_lt hcount
      calc
        _ ≤ lo.card * B^e := by simpa using hmono
        _ < B * B^e := Nat.mul_lt_mul_of_pos_right hcard (Nat.pow_pos hB)
        _ = B^(e+1) := by rw [pow_succ, Nat.mul_comm]
  have hMid : (∑ x ∈ mid, B ^ f x) = mid.card * B ^ e := by
    calc
      _ = ∑ _x ∈ mid, B ^ e := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by simp
  have hHi : B ^ (e+1) ∣ (∑ x ∈ hi, B ^ f x) := by
    apply dvd_sum
    intro x hx
    exact Nat.pow_dvd_pow _ (by have := (mem_filter.mp hx).2; omega)
  obtain ⟨q,hq⟩ := hHi
  have hm : mid.card < B := (card_filter_le _ _).trans_lt hcount
  rw [hpart,hMid,hq,pow_succ]
  have hfactor : (∑ x ∈ lo, B ^ f x) + mid.card * B ^ e + B ^ e * B * q =
      (∑ x ∈ lo, B ^ f x) + B^e*(mid.card+B*q) := by
    rw [Nat.mul_add,Nat.mul_comm mid.card,Nat.mul_assoc (B^e),Nat.add_assoc]
  rw [hfactor,digit,Nat.add_mul_div_left _ _ (Nat.pow_pos hB),Nat.div_eq_of_lt hLo,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]


end PackedHamming

open Finset OMA.S_mo_491521

namespace PackedHamming

abbrev Word (n : Nat) := Fin n → Fin 2

def asList {n : Nat} (y : Word n) : List Bool := List.ofFn fun i => decide (y i=1)

@[simp] theorem asList_length {n : Nat} (y : Word n) : (asList y).length=n := by
  simp [asList]

def penalty (a b : Fin 2) : Nat := if a=b then 0 else 1

def seam (p : Option (Fin 2)) (b : Fin 2) : Nat :=
  match p with
  | none => 0
  | some a => penalty a b

def firstEdge (p : Option (Fin 2)) : {n : Nat} → Word n → Nat
  | 0, _ => 0
  | _+1, x => seam p (x 0)

-- This is the adjacent-edge cardinality identity from the R5 reduction.
private theorem adjacent_sum {m : Nat} (x : Word (m+1)) :
    jumps x=∑ i : Fin m, if x i.castSucc≠x i.succ then 1 else 0 := by
  have equ (i : Fin m) : (∃ j : Fin (m+1), j.val=i.castSucc.val+1 ∧ x i.castSucc≠x j) ↔ x i.castSucc≠x i.succ := by
    constructor
    · rintro ⟨j,h,ne⟩; exact (Fin.ext h : j=i.succ) ▸ ne
    · intro h; exact ⟨_,rfl,h⟩
  have last : ¬ ∃ j : Fin (m+1), j.val=(Fin.last m).val+1 ∧ x (Fin.last m)≠x j := by
    rintro ⟨j,h,_⟩; have := j.isLt; simp at h; omega
  unfold jumps
  rw [card_filter,Fin.sum_univ_castSucc]
  simp only [last,if_false,add_zero]
  exact sum_congr rfl (fun i _ => if_congr (equ i) rfl rfl)

private theorem jump_cons {n : Nat} (b : Fin 2) (x : Word n) :
    jumps (Fin.cons b x) = firstEdge (some b) x + jumps x := by
  cases n with
  | zero => simp [firstEdge, OMA.S_mo_491521.jumps]
  | succ n =>
      rw [adjacent_sum, adjacent_sum, Fin.sum_univ_succ]
      have h0 : (0 : Fin (n+1)).castSucc = (0 : Fin (n+2)) := rfl
      simp only [h0, Fin.cons_zero, Fin.cons_succ, firstEdge, seam, penalty]
      congr 1
      · by_cases h : b=x 0 <;> simp [h]

private theorem dist_cons {n : Nat} (a b : Fin 2) (x y : Word n) :
    hammingDist (Fin.cons (α:=fun _ : Fin (n+1) => Fin 2) a x) (Fin.cons b y) =
      penalty a b + hammingDist x y := by
  unfold hammingDist
  rw [card_filter,card_filter,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,penalty]
  by_cases h : a=b <;> simp [h]

def polynomial (B L : Nat) {n : Nat} (y : Word n) (p : Option (Fin 2)) : Nat :=
  ∑ x : Word n, B ^ (L*hammingDist x y + firstEdge p x + jumps x)

theorem polynomial_cons {n : Nat} (B L : Nat) (y : Word n) (b : Fin 2) (p : Option (Fin 2)) :
    polynomial B L (Fin.cons b y) p =
      ∑ a : Fin 2, B ^ (L*penalty a b + seam p a)*polynomial B L y (some a) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)
  let f (x : Word (n+1)) : Nat := B^(L*hammingDist x (Fin.cons b y) + firstEdge p x + jumps x)
  change (∑ x, f x)=_
  rw [← E.sum_comp f,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  unfold polynomial
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change B^(L*hammingDist (Fin.cons (α:=fun _ : Fin (n+1) => Fin 2) a x) (Fin.cons b y) +
      seam p a + jumps (Fin.cons a x)) = _
  rw [dist_cons,jump_cons,← pow_add,Nat.mul_add]
  congr 1
  omega

def select (T : Counts) (p : Option (Fin 2)) : Nat :=
  match p with
  | none => T.free
  | some a => if a=0 then T.zero else T.one

theorem encode_polynomial {n : Nat} (B L : Nat) (y : Word n) (p : Option (Fin 2)) :
    select (encode B L (asList y)) p = polynomial B L y p := by
  induction n generalizing p with
  | zero =>
    cases p <;> simp [select,encode,asList,polynomial,firstEdge,OMA.S_mo_491521.jumps,hammingDist]
  | succ n ih =>
    let h := y 0
    let tail := Fin.tail y
    have hc : Fin.cons h tail=y := Fin.cons_self_tail y
    conv_rhs => rw [←hc]
    have hList : asList y = decide (h=1) :: asList tail := by
      simp [asList,List.ofFn_succ,h,tail,Fin.tail]
    rw [hList,encode,polynomial_cons,Fin.sum_univ_two]
    have z : (encode B L (asList tail)).zero = polynomial B L tail (some 0) := by
      simpa [select] using ih tail (some 0)
    have o : (encode B L (asList tail)).one = polynomial B L tail (some 1) := by
      simpa [select] using ih tail (some 1)
    rw [←z,←o]
    generalize hh : h = b
    fin_cases b
    all_goals
      cases p with
      | none => simp [select,penalty,seam] <;> ring
      | some a => fin_cases a <;> simp [select,penalty,seam,pow_add] <;> ring


end PackedHamming

open Finset OMA.S_mo_491521

namespace PackedHamming

private theorem fold_add_map {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun a b => a+f b) init = init+(l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem range_map_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

private theorem code_injective {L u v t s : Nat} (hL : 0<L) (ht : t<L) (hs : s<L) :
    L*u+t = L*v+s ↔ u=v ∧ t=s := by
  constructor
  · intro h
    have h1 := congrArg (fun a => a/L) h
    have h2 := congrArg (fun a => a%L) h
    simp only [Nat.mul_add_div hL,Nat.div_eq_of_lt ht,Nat.div_eq_of_lt hs,Nat.add_zero] at h1
    have w (a b : Nat) (hb : b<L) : (L*a+b)%L=b := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    simp only [w _ _ ht,w _ _ hs] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem count_asList {n : Nat} (y : Word n) (d k : Nat) :
    count (asList y) d k = #{x : Word n | hammingDist x y≤d ∧ k<jumps x} := by
  have hcard : (univ : Finset (Word n)).card < 2^(n+1) := by
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,pow_succ]
    have hp : 0<2^n := Nat.pow_pos (by decide)
    omega
  have hj (x : Word n) : jumps x≤n := by
    unfold jumps
    exact (card_filter_le _ _).trans (by simp)
  have hzero (x : Word n) : firstEdge none x=0 := by cases n <;> rfl
  unfold count
  simp only [asList_length,fold_add_map,range_map_sum,Nat.zero_add]
  have hf : (encode (2^(n+1)) (n+1) (asList y)).free =
      polynomial (2^(n+1)) (n+1) y none := encode_polynomial _ _ y none
  rw [hf]
  simp only [polynomial,hzero,Nat.add_zero,digit_sum_powers _ _ _ _ hcard,card_filter]
  simp_rw [sum_comm (s:=range (n-k)) (t:=(univ : Finset (Word n)))]
  rw [sum_comm (s:=range (d+1)) (t:=(univ : Finset (Word n)))]
  apply sum_congr rfl
  intro x _
  have hr : (∑ v ∈ range (d+1),
      ∑ o ∈ range (n-k), if (n+1)*hammingDist x y+jumps x=(n+1)*v+(k+1+o) then 1 else 0) =
      if hammingDist x y≤d ∧ k<jumps x then 1 else 0 := by
    have hJ := hj x
    have hterm (v : Nat) : (∑ o ∈ range (n-k),
        if (n+1)*hammingDist x y+jumps x=(n+1)*v+(k+1+o) then 1 else 0) =
        if hammingDist x y=v ∧ k<jumps x then 1 else 0 := by
      have eq : ∀ o ∈ range (n-k),
          ((n+1)*hammingDist x y+jumps x=(n+1)*v+(k+1+o)) ↔
          hammingDist x y=v ∧ jumps x=k+1+o := by
        intro o ho
        rw [mem_range] at ho
        exact code_injective (by omega) (by omega) (by omega)
      calc
        _ = ∑ o ∈ range (n-k), if hammingDist x y=v ∧ jumps x=k+1+o then 1 else 0 := by
          apply sum_congr rfl
          exact fun o ho => if_congr (eq o ho) rfl rfl
        _ = _ := by
          by_cases hv : hammingDist x y=v
          · by_cases hk : k<jumps x
            · have he (o : Nat) : jumps x=k+1+o ↔ o=jumps x-(k+1) := by omega
              have hm : jumps x-(k+1) ∈ range (n-k) := mem_range.mpr (by omega)
              simp [hv,hk,he,hm]
            · simp [hv,hk,show ∀ o : Nat, jumps x≠k+1+o by intro o; omega]
          · simp [hv]
    simp_rw [hterm]
    by_cases hk : k<jumps x
    · simp [hk,eq_comm (a:=hammingDist x y),Nat.lt_succ_iff]
    · simp [hk]
  exact hr


end PackedHamming

namespace PackedHamming

open ShortCutJ2

theorem triple_eq_list (a b c n : Nat) (h : a+b+c=n) :
    (List.ofFn fun i : Fin n => decide (center n (a,b,c) i=1)) = triple a b c := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_ofFn, triple, List.append_eq, List.getElem?_append,
    List.length_replicate, List.getElem?_replicate, ite_self]
  by_cases bounded : i < n
  · rw [dif_pos bounded]
    by_cases left : i < a
    · have hCenter : ¬(a ≤ i ∧ i < a+b) := by omega
      simp [center, left, hCenter]
    · by_cases middle : i < a+b
      · have hCenter : a ≤ i ∧ i < a+b := ⟨by omega, middle⟩
        have hIndex : i-a < b := by omega
        simp [center, left, hCenter, hIndex]
      · have hCenter : ¬(a ≤ i ∧ i < a+b) := by omega
        have notMiddle : ¬ i-a < b := by omega
        have hIndex : i-a-b < c := by omega
        simp [center, left, hCenter, notMiddle, hIndex]
  · rw [dif_neg bounded]
    have notLeft : ¬ i < a := by omega
    have notMiddle : ¬ i-a < b := by omega
    have notRight : ¬ i-a-b < c := by omega
    simp [notLeft, notMiddle, notRight]

theorem eraseLongest_eq_list (a b c n t : Nat) (h : a+b+c=n)
    (ht : t ≤ lengthLongest (a,b,c)) :
    (List.ofFn fun i : Fin (n-t) => decide (center (n-t) (trimLongest (a,b,c) t) i=1)) =
      eraseLongest a b c t := by
  simp only [lengthLongest, Prod.fst, Prod.snd] at ht
  by_cases h₁ : b ≤ a ∧ c ≤ a
  · have hta : t ≤ a := by omega
    simp only [trimLongest, eraseLongest, if_pos h₁]
    exact triple_eq_list (a-t) b c (n-t) (by omega)
  · by_cases h₂ : c ≤ b
    · have htb : t ≤ b := by omega
      simp only [trimLongest, eraseLongest, if_neg h₁, if_pos h₂]
      exact triple_eq_list a (b-t) c (n-t) (by omega)
    · have htc : t ≤ c := by omega
      simp only [trimLongest, eraseLongest, if_neg h₁, if_neg h₂]
      exact triple_eq_list a b (c-t) (n-t) (by omega)

theorem test_of_allTriples (a b c n : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : a+b+c=n) (ht : allTriples n=true) :
    test a b c=true := by
  have h := List.all_eq_true.mp ht (a-1) (List.mem_range.mpr (by omega))
  have h' := List.all_eq_true.mp h (b-1) (List.mem_range.mpr (by omega))
  simpa only [show a-1+1=a by omega,show b-1+1=b by omega,
    show n-(a-1)-2-(b-1)=c by omega] using h'


end PackedHamming

namespace PackedHamming

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allTriples11 : allTriples 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allTriples12 : allTriples 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allTriples13 : allTriples 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allTriples14 : allTriples 14 = true := by decide +kernel

end PackedHamming

namespace PackedHamming

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allTriples15 : allTriples 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allTriples16 : allTriples 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allTriples17 : allTriples 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allTriples18 : allTriples 18 = true := by decide +kernel

end PackedHamming

open Finset OMA.S_mo_491521

namespace PackedHamming

open ShortCutJ2 (center trimLongest startLongest lengthLongest center_trim
  longest_start_flat two_jumps_center)

def outside {n : Nat} (y : Word n) (d k : Nat) : Nat :=
  #{x : Word n | hammingDist x y ≤ d ∧ k < jumps x}

private theorem outside_shift {n : Nat} (y : Word n) (d k : Nat) (b : Fin 2) :
    outside (fun i => y i+b) d k = outside y d k := by
  let E : Word n ≃ Word n :=
    ⟨fun x i=>x i+b,fun x i=>x i-b,fun x=>by funext i; simp,fun x=>by funext i; simp⟩
  have hj (x : Word n) : jumps (E x)=jumps x := by
    have ne (a c : Fin 2) : a+b≠c+b ↔ a≠c := by simp
    unfold jumps
    simp only [E,Equiv.coe_fn_mk,ne]
  have hd (x : Word n) : hammingDist (E x) (E y)=hammingDist x y :=
    hammingDist_comp (x:=x) (y:=y) (fun _ a=>a+b) (fun _ _ _ h=>add_right_cancel h)
  unfold outside
  symm
  apply card_equiv E
  intro x
  simp only [mem_filter,mem_univ,true_and]
  change (_ ∧ _) ↔ (hammingDist (E x) (E y)≤d ∧ k < jumps (E x))
  rw [hd,hj]

theorem short_two_jump_exact_cut {n : Nat} (y : Word n) (hn' : 11 ≤ n)
    (hj : jumps y=2) (cert : allTriples n=true) :
    ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j ∧
      ∃ u : Word (n-1), ∃ v : Word (n-2),
        (∀ a : Fin (n-1), ∃ b : Fin n, b.val=a.val+(if a.val < i.val then 0 else 1) ∧ u a=y b) ∧
        (∀ a : Fin (n-2), ∃ b : Fin n, b.val=a.val+(if a.val < i.val then 0 else 2) ∧ v a=y b) ∧
        outside u 4 5 + outside v 3 3 + (n-6).choose 2 ≤ outside y 4 5 := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨a,b,c,ha,hb,hc,hn,hy⟩ := two_jumps_center y hj
  let r := (a,b,c)
  have hlong : 2 ≤ lengthLongest r := by
    simp only [r,lengthLongest,Prod.fst,Prod.snd]
    omega
  have hOne : 1 ≤ lengthLongest (a,b,c) := Nat.le_trans (by decide : 1 ≤ 2) hlong
  have test_ok := test_of_allTriples a b c (m+1) ha hb hc hn cert
  unfold test at test_ok
  have good := of_decide_eq_true test_ok
  have hr : asList (center (m+1) r)=triple a b c := triple_eq_list a b c _ hn
  have ht₁ : asList (center (m+1-1) (trimLongest r 1))=eraseLongest a b c 1 :=
    eraseLongest_eq_list a b c _ 1 hn hOne
  have ht₂ : asList (center (m+1-2) (trimLongest r 2))=eraseLongest a b c 2 :=
    eraseLongest_eq_list a b c _ 2 hn hlong
  rw [←ht₁,←ht₂,←hr,hn] at good
  rw [←show (m+1-6)-1=m+1-7 by omega,←Nat.choose_two_right] at good
  simp only [count_asList] at good
  obtain ⟨i,j,hi,hj,hflat⟩ := longest_start_flat a b c _ hn ha hb hc hn'
  refine ⟨i,j,hj,by rw [hy i,hy j,hflat],?_,?_,?_,?_,?_⟩
  · exact fun p=>center (m+1-1) (trimLongest r 1) p + y 0
  · exact fun p=>center (m+1-2) (trimLongest r 2) p + y 0
  · intro p
    let q : Fin (m+1) := ⟨p.val+(if p.val < startLongest r then 0 else 1),
      by have := p.isLt; split <;> omega⟩
    refine ⟨q,by simp [q,hi,r],?_⟩
    rw [hy q]
    exact congrArg (fun v=>v+y 0) (center_trim a b c _ 1 hn hOne p)
  · intro p
    let q : Fin (m+1) := ⟨p.val+(if p.val < startLongest r then 0 else 2),
      by have := p.isLt; split <;> omega⟩
    refine ⟨q,by simp [q,hi,r],?_⟩
    rw [hy q]
    exact congrArg (fun v=>v+y 0) (center_trim a b c _ 2 hn hlong p)
  · have hword : y=(fun p=>center (m+1) r p+y 0) := funext hy
    conv_rhs => rw [hword]
    rw [outside_shift, outside_shift, outside_shift]
    simpa only [outside] using good


end PackedHamming

open OMA.S_mo_491521

namespace PackedHamming

theorem allTriples_short (n : Nat) (hn : 11≤n) (hl : n≤18) : allTriples n=true := by
  interval_cases n
  · exact allTriples11
  · exact allTriples12
  · exact allTriples13
  · exact allTriples14
  · exact allTriples15
  · exact allTriples16
  · exact allTriples17
  · exact allTriples18

theorem short_two_jump_cut {n : Nat} (y : Word n) (hn : 11≤n) (hl : n≤18) (hj : jumps y=2) :
    ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j ∧
      ∃ u : Word (n-1), ∃ v : Word (n-2),
        (∀ a : Fin (n-1), ∃ b : Fin n, b.val=a.val+(if a.val < i.val then 0 else 1) ∧ u a=y b) ∧
        (∀ a : Fin (n-2), ∃ b : Fin n, b.val=a.val+(if a.val < i.val then 0 else 2) ∧ v a=y b) ∧
        outside u 4 5 + outside v 3 3 + (n-6).choose 2 ≤ outside y 4 5 :=
  short_two_jump_exact_cut y hn hj (allTriples_short n hn hl)


end PackedHamming

open PackedHamming (outside)

private theorem const_outside_one {n d k : ℕ} :
    outside (fun _ : Fin n => (1 : Fin 2)) d k =
      outside (fun _ : Fin n => (0 : Fin 2)) d k := by
  simpa using PackedHamming.outside_shift (fun _ : Fin n => (0 : Fin 2)) d k 1

theorem OMA.solution : OMA.R_mo_491521_R5.H4 := by
  intro n d y hd h
  rcases h with h | ⟨rfl,hJ,hLong⟩ | ⟨rfl,hJ,hLong⟩ | ⟨rfl,hJ,hLong⟩ | ⟨rfl,hLow,hHigh,hLong⟩
  · by_cases hs : d=4 ∧ jumps y=2 ∧ n≤18
    · obtain ⟨rfl,hj,hm⟩ := hs
      have hn : 11≤n := by
        rcases h.2.2 with ⟨_,b⟩ | ⟨b,_⟩
        · simpa [hj] using b
        · omega
      obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
      obtain ⟨_,_,_,_,u,v,_,_,hCut⟩ := PackedHamming.short_two_jump_cut y hn hm hj
      refine ⟨u,v,?_⟩
      have hC := H1Aux.R5Endpoint.RunCounts.Deletion.constant_endpoint_binomial m 4
        (by decide) (by omega)
      change outside (fun _ : Fin (m+3) => 0) 4 5 =
        outside (fun _ : Fin (m+2) => 0) 4 5 +
        outside (fun _ : Fin (m+1) => 0) 3 3 + (m+1-4).choose 2 at hC
      change outside u 4 5 + outside v 3 3 + outside (fun _ : Fin (m+3) => 1) 4 5 ≤
        outside y 4 5 + outside (fun _ : Fin (m+2) => 1) 4 5 +
          outside (fun _ : Fin (m+1) => 1) 3 3
      rw [const_outside_one,const_outside_one,const_outside_one,hC]
      rw [show m+3-6=m+1-4 by omega] at hCut
      omega
    · have old : H1Aux.R5Endpoint.RunCounts.Deletion.lowGuardedLength n (d-2) (jumps y) := by
        rcases h.2.2 with ⟨hr,hL⟩ | ⟨hr,hL⟩
        · left
          refine ⟨hr,?_⟩
          by_cases hJ : jumps y=2
          · simp [H1Aux.LowTransition.gapTwo,hJ]
            have hD : d=4 := by omega
            by_contra hn
            exact hs ⟨hD,hJ,by omega⟩
          · simpa [H1Aux.LowTransition.gapTwo,hJ] using hL
        · exact Or.inr ⟨hr,hL⟩
      obtain ⟨_,_,_,_,u,v,_,_,he⟩ :=
        H1Aux.ThirdDiagonal.r5_h1_exact_low_guarded y hd h.1 h.2.1 old
      exact ⟨u,v,he⟩
  · obtain ⟨_,_,_,_,u,v,_,_,hCut⟩ :=
      H1Aux.ThirdDiagonal.r5_radius_four_three_jumps_long y (by decide) rfl hJ hLong
    exact ⟨u,v,hCut⟩
  · obtain ⟨_,_,_,_,u,v,_,_,hCut⟩ :=
      H1Aux.ThirdDiagonal.r5_radius_four_four_flat y (by omega) (by omega) (by simpa [hJ] using hLong)
    exact ⟨u,v,hCut⟩
  · obtain ⟨_,_,_,_,u,v,_,_,hCut⟩ :=
      H1Aux.ThirdDiagonal.r5_radius_four_four_flat y (by omega) (by omega) (by simpa [hJ] using hLong)
    exact ⟨u,v,hCut⟩
  · obtain ⟨_,_,_,_,u,v,_,_,hCut⟩ :=
      H1Aux.ThirdDiagonal.r5_radius_five_low_jumps_long y (by decide) rfl hLow hHigh hLong
    exact ⟨u,v,hCut⟩
