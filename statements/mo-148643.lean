import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Card

/-!
# The integer constant in the entropy-compression bound for k-CNF

Source: https://mathoverflow.net/questions/148643 (Kolmogorov complexity proof of Lovasz local lemma)
Credit: @lee-young-jik

Conventions: c is a whole number of bits of slack, k is positive and a
clause uses k distinct variables. Dependency counts OTHER clauses sharing
a variable. Thus c = 2 means 4 d ≤ 2^k. We give a randomized polynomial
time bound, not a deterministic algorithm or a threshold over real c.

Clause i forbids the single pattern b i on the variables v i. Start with
a uniformly random assignment and a work list of all clauses. Pop one
clause per step. If it fails, replace its k bits by a uniformly chosen
pattern other than the forbidden one and prepend all its neighbors.
A random pattern takes fewer than or equal to two trials in expectation
by rejection sampling. Each step needs only polynomial work in n,m,k.
The recursion below specifies the failure probability by conditioning on
the fresh choice, not an instruction to enumerate the probability tree.
Failure counts both an unfinished list at the cutoff and a bad output.
The bound permits independent restarts with expected at most two runs.
-/

namespace OMA.S_mo_148643
open Finset

variable {n m k : ℕ}

noncomputable def neighbors (v : Fin m → (Fin k ↪ Fin n)) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => j ≠ i ∧ ∃ a b, v j a = v i b

def bad (v : Fin m → (Fin k ↪ Fin n)) (b : Fin m → Fin k → Bool)
    (i : Fin m) (x : Fin n → Bool) : Prop := x ∘ (v i) = b i

def solves (v : Fin m → (Fin k ↪ Fin n)) (b : Fin m → Fin k → Bool)
    (x : Fin n → Bool) : Prop := ∀ i, ¬ bad v b i x

noncomputable def failure (v : Fin m → (Fin k ↪ Fin n)) (b : Fin m → Fin k → Bool) :
    ℕ → List (Fin m) → (Fin n → Bool) → ℝ
  | 0, l, x => open Classical in if l = [] ∧ solves v b x then 0 else 1
  | _+1, [], x => open Classical in if solves v b x then 0 else 1
  | t+1, i :: l, x => open Classical in
    if bad v b i x then
      (∑ y ∈ Finset.univ.erase (b i),
        failure v b t ((neighbors v i).toList ++ l) (Function.extend (v i) y x)) /
        (2 ^ k - 1)
    else failure v b t l x

def budget (m : ℕ) : ℕ := 24 * (m+1) * (2*m+1)

/-- Two bits suffice, including a polynomial cutoff and an actual satisfying
assignment. One bit cannot suffice even with unlimited time. -/
theorem main :
    (∀ n m k : ℕ, 0 < k →
      ∀ (v : Fin m → (Fin k ↪ Fin n)) (b : Fin m → Fin k → Bool),
        (∀ i, 4 * (neighbors v i).card ≤ 2^k) →
        (∃ x, solves v b x) ∧
        (∑ x, failure v b (budget m) Finset.univ.toList x) ≤ (2:ℝ)^n / 2) ∧
    (∃ (v : Fin 2 → (Fin 1 ↪ Fin 1)) (b : Fin 2 → Fin 1 → Bool),
      (∀ i, 2 * (neighbors v i).card ≤ 2^1) ∧ ¬ ∃ x, solves v b x) := by
  sorry

end OMA.S_mo_148643
