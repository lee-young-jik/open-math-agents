import OMAStatements.S_mo_357803
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
namespace OMA.R_mo_357803_R1
open OMA.S_mo_357803
lemma move_lt {b c : Board} (h : SafeMove b c) : c < b := by
  obtain ⟨u,k,hk,_,rfl⟩ := h
  apply lt_of_le_not_ge
  · intro v
    simp only [bite]
    split
    · exact min_le_left _ _
    · exact le_rfl
  · intro he
    have hc := he u
    simp only [bite, le_refl, if_true] at hc
    exact hk.not_ge (le_trans hc (min_le_right _ _))

lemma outcome (b : Board) : Losing b ↔ ∀ c, SafeMove b c → ¬ Losing c := by
  conv => lhs; unfold Losing; rw [WellFounded.fix_eq]
  exact ⟨fun h c hc => h c (move_lt hc) hc,fun h c _ => h c⟩

lemma unique_bite {b : Board} (u : Cell) (k l : ℕ)
    (hk : k < l) (hl : (l : WithTop ℕ) < b u)
    (safe : u ≠ (0,0) ∨ k ≠ 0)
    (hp : Losing (bite b u k)) : ¬ Losing (bite b u l) := by
  intro hz
  apply (outcome _).mp hz (bite b u k) _ hp
  refine ⟨u,k,?_,safe,?_⟩
  · simp only [bite, le_refl, if_true, min_eq_right hl.le]
    exact WithTop.coe_lt_coe.mpr hk
  · funext v
    by_cases e : u ≤ v
    · simp only [bite, e, if_true, min_assoc,
        min_eq_right (WithTop.coe_le_coe.mpr hk.le)]
    · simp only [bite,e,if_false]

open Filter
lemma interchange (b : Board) (q u : Cell) (n k : ℕ) :
    bite (bite b q n) u k = bite (bite b u k) q n := by
  funext v
  by_cases h : u ≤ v <;> by_cases g : q ≤ v <;>
    simp only [bite,h,g,if_true,if_false,min_right_comm]

lemma absorbs (b : Board) {q u : Cell} {n k : ℕ} (h : u ≤ q) (d : k ≤ n) :
    bite (bite b q n) u k = bite b u k := by
  funext v
  by_cases g : q ≤ v
  · simp only [bite,g,le_trans h g,if_true,min_assoc,
      min_eq_right (WithTop.coe_le_coe.mpr d)]
  · simp only [bite,g,if_false]

lemma escapeEverywhere (b : Board) (q : Cell) (ht : b q = ⊤) (hp : Losing b) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ (u : Cell) (k : ℕ), u ≠ q ∧ b u = ⊤ ∧ D < k ∧
      (u ≤ q → n < k) ∧ (q ≤ u → k < n) ∧ Losing (bite (bite b q n) u k) := by
  let bound (u : Cell) := max D ((b u).untopD 0)
  have avoid : ∀ᶠ n : ℕ in atTop, ∀ u : Cell, ∀ k : Fin (bound u + 1),
      (n : WithTop ℕ) < bite b u k.val q → ¬ Losing (bite (bite b q n) u k.val) := by
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro k
    by_cases e : ∃ m : ℕ, 0 < m ∧ Losing (bite (bite b q m) u k.val)
    · obtain ⟨m,hm,he⟩ := e
      rw [interchange] at he
      refine (eventually_gt_atTop m).mono fun n hn hh => ?_
      rw [interchange]
      exact unique_bite q m n hn hh (.inr hm.ne') he
    · exact (eventually_gt_atTop 0).mono fun n hn _ h => e ⟨n,hn,h⟩
  refine (avoid.and (eventually_gt_atTop 0)).mono ?_
  rintro n ⟨hn,hn0⟩
  have hn' : (n : WithTop ℕ) < b q := ht.symm ▸ WithTop.coe_lt_top n
  have notP := (outcome b).mp hp _ ⟨q,n,hn',.inr hn0.ne',rfl⟩
  rw [outcome] at notP
  push Not at notP
  obtain ⟨_,⟨u,k,hk,safe,rfl⟩,hz⟩ := notP
  have hbase : (k : WithTop ℕ) < b u := lt_of_lt_of_le hk (by
    unfold bite; split; exact min_le_left _ _; exact le_rfl)
  have up : u ≤ q → n < k := by
    intro hu
    by_contra! h
    rw [absorbs b hu h] at hz
    exact (outcome b).mp hp _ ⟨u,k,hbase,safe,rfl⟩ hz
  have down : q ≤ u → k < n := by
    intro hu
    simp only [bite,hu,if_true,lt_min_iff] at hk
    exact WithTop.coe_lt_coe.mp hk.2
  have hnq : (n : WithTop ℕ) < bite b u k q := by
    by_cases e : u ≤ q
    · simp only [bite,e,if_true,lt_min_iff]
      exact ⟨hn',WithTop.coe_lt_coe.mpr (up e)⟩
    · simpa only [bite,e,if_false] using hn'
  have hbig : bound u < k := lt_of_not_ge fun h =>
    hn u ⟨k,Nat.lt_succ_of_le h⟩ hnq hz
  have inf : b u = ⊤ := by
    by_contra ne
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp ne
    have lo : (b u).untopD 0 < k := lt_of_le_of_lt (le_max_right _ _) hbig
    rw [← ha] at lo hbase
    exact (WithTop.coe_lt_coe.mp hbase).not_ge (le_of_lt lo)
  have ne : u ≠ q := fun e => (up e.le).not_ge (down e.ge).le
  exact ⟨u,k,ne,inf,lt_of_le_of_lt (le_max_left _ _) hbig,up,down,hz⟩



/- For a losing board, after any sufficiently high cut on an infinite
column, there must be a winning reply above any prescribed threshold
on a different originally infinite column. The relative heights are
forced for comparable cells. Only boards passing this test remain.
In H1 the infinity ideal is the square. In H2 it must be a hook in
one of the two orientations, since the middle cell is finite. -/

def H1 : Prop :=
  ∀ b : Board, Quadruple b → b (1,1) = ⊤ →
    b ≠ exampleBoard → b ≠ exampleBoard ∘ Prod.swap →
    (∀ q : Cell, b q = ⊤ → ∀ D : ℕ,
      ∀ᶠ n : ℕ in atTop, ∃ (u : Cell) (k : ℕ), u ≠ q ∧ b u = ⊤ ∧ D < k ∧
        (u ≤ q → n < k) ∧ (q ≤ u → k < n) ∧ Losing (bite (bite b q n) u k)) →
    ∃ c : Board, SafeMove b c ∧ ∀ d : Board, SafeMove c d → ¬ Losing d

def H2 : Prop :=
  ∀ b : Board, Quadruple b → b (1,1) ≠ ⊤ →
    b ≠ exampleBoard → b ≠ exampleBoard ∘ Prod.swap →
    (∀ q : Cell, b q = ⊤ → ∀ D : ℕ,
      ∀ᶠ n : ℕ in atTop, ∃ (u : Cell) (k : ℕ), u ≠ q ∧ b u = ⊤ ∧ D < k ∧
        (u ≤ q → n < k) ∧ (q ≤ u → k < n) ∧ Losing (bite (bite b q n) u k)) →
    ∃ c : Board, SafeMove b c ∧ ∀ d : Board, SafeMove c d → ¬ Losing d

theorem main : H1 → H2 → type_of% @OMA.S_mo_357803.main := by
  intro square hook b quad lost
  by_contra! neither
  have replies := fun (q : Cell) (hq : b q = ⊤) (D : ℕ) =>
    escapeEverywhere b q hq lost D
  have win : ∃ c : Board, SafeMove b c ∧ ∀ d : Board, SafeMove c d → ¬ Losing d := by
    by_cases h : b (1,1) = ⊤
    · exact square b quad h neither.1 neither.2 replies
    · exact hook b quad h neither.1 neither.2 replies
  obtain ⟨c,hm,hc⟩ := win
  exact (outcome b).mp lost c hm ((outcome c).mpr hc)

end OMA.R_mo_357803_R1
