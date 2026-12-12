import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat

/-!
# Exact optimal guess counts for permutation feedback

Source: Richard Stanley, https://mathoverflow.net/questions/497111
The main optimization question and related question (1) ask for optimal adaptive
play and the uniform expected cost. Take D = univ for the whole permutation
or D = {0} for its first entry (indices start at zero). Every query is a
permutation, with the full agreement set returned, even for a singleton D.
With infer = true one may announce the requested entries once determined.
With infer = false one must actually guess them correctly in a round.
The full-match version has a much stronger closed formula in Kutin, Smithline
and Vatter, arXiv:2609.01874. Here the answer is an exact finite recurrence
for every target set, including the first-entry variant. It makes no claim
about asymptotics or the separate Latin rectangle question.

A deterministic adaptive policy is a decision tree. Only finitely many secrets
are possible, so any policy terminating for each of them can be truncated
beyond its longest realized path. Costs below are totals over the candidate
set S. Dividing the optimum by |S| gives the uniform expectation, in particular
by n! at the initial state. The recurrence only ranges over single guesses
whose continuing cells are strictly smaller. The competing trees have no
such restriction, no depth limit, and may guess outside S.
-/

namespace OMA.S_mo_497111

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

inductive Policy (n : ℕ) where
  | announce (a : P n)
  | ask (g : P n) (next : Finset (Fin n) → Policy n)

variable {n : ℕ} (D : Finset (Fin n)) (infer : Bool)

def reply (g w : P n) := Finset.univ.filter fun i => g i = w i

def wins : Policy n → P n → Prop
  | .announce a, w => infer = true ∧ D ⊆ reply a w
  | .ask g next, w => D ⊆ reply g w ∨ wins (next (reply g w)) w

def cost : Policy n → P n → ℕ
  | .announce _, _ => 0
  | .ask g next, w => 1 + if D ⊆ reply g w then 0 else cost (next (reply g w)) w

def cell (S : Finset (P n)) (g : P n) (r : Finset (Fin n)) :=
  S.filter fun w => ¬ D ⊆ reply g w ∧ reply g w = r

def moves (S : Finset (P n)) : Finset (P n) :=
  Finset.univ.filter fun g => ∀ r, (cell D S g r).card < S.card

def ready (S : Finset (P n)) : Prop :=
  ∃ a : P n, ∀ w ∈ S, infer = true ∧ D ⊆ reply a w

noncomputable def value : ℕ → Finset (P n) → ℕ
  | 0, _ => 0
  | k+1, S => by
    classical
    exact if ready D infer S then 0 else S.card +
      sInf ((moves D S).image fun g => ∑ r, value k (cell D S g r) : Set ℕ)

theorem main : ∀ (n : ℕ) (D : Finset (Fin n)) (infer : Bool) (S : Finset (P n)),
    IsLeast {c : ℕ | ∃ t : Policy n, (∀ w ∈ S, wins D infer t w) ∧
      c = ∑ w ∈ S, cost D t w} (value D infer S.card S) := by sorry

end OMA.S_mo_497111
