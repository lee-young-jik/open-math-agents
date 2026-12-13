import Mathlib

/-!
# Pancake diameter and polynomially bounded many-one reductions
Source: https://mathoverflow.net/questions/441249

Encoding matters, as the comments on MO emphasize. We use the decision
version f(n) ≤ k, with the stack size n in unary. Equivalently one can
use binary sizes when the reduction has polynomially bounded numerical n.
The result is an explicit simulation, independent of any diameter formula.
See also Mahaney's sparse-set theorem for the general complexity background.

V tests a completed binary certificate for a fixed input. At any partial
assignment p with d bits left, R d p is the proposed many-one reduction
of the residual verification problem to a pancake threshold of size < b.
For instance, apply a reduction from SAT to the formula after fixing p.
The search below uses no pancake oracle. It calls R once per child and
uses only filtering and maximum selection on the resulting labels.
We count the number of labels requested and bound the final frontier.
A converse map uses two constant instances. The complexity interpretation
in terms of polynomial-time SAT reductions is explained in the PR.
-/

namespace OMA.S_mo_441249

def flip (p : List ℕ) (i : ℕ) : List ℕ := (p.take i).reverse ++ p.drop i

def DiameterLE (n k : ℕ) : Prop :=
  ∀ p : List ℕ, p.Perm (List.range n) →
    ∃ moves : List ℕ, moves.length ≤ k ∧ (∀ i ∈ moves, i ≤ n) ∧
      moves.foldl flip p = List.range n

abbrev Bits := List Bool
abbrev Label (b : ℕ) := Fin b × ℕ
abbrev Reduce (b : ℕ) := ℕ → Bits → Label b

def possible (V : Bits → Bool) (d : ℕ) (p : Bits) : Prop :=
  ∃ w : Bits, w.length = d ∧ V (p ++ w) = true

def extend (X : List Bits) : List Bits :=
  (X.map fun p => p ++ [false]) ++ (X.map fun p => p ++ [true])

def prune {b : ℕ} (data : List (Bits × Label b)) : List Bits :=
  (List.finRange b).filterMap fun j =>
    ((data.filter fun a => a.2.1 == j).argmax fun a => a.2.2).map Prod.fst

def run {b : ℕ} (R : Reduce b) : ℕ → List Bits → List Bits × ℕ
  | 0, X => (X,0)
  | d+1, X =>
    let data := (extend X).map fun p => (p, R d p)
    let next := run R d (prune data)
    (next.1, data.length + next.2)

def fixedInstance (answer : Bool) : ℕ × ℕ := if answer then (1,0) else (2,0)

theorem main :
    (∀ a : Bool, a = true ↔ DiameterLE (fixedInstance a).1 (fixedInstance a).2) ∧
    ∀ (b D : ℕ) (V : Bits → Bool) (R : Reduce b),
      (∀ d (p : Bits), p.length + d = D →
        (possible V d p ↔ DiameterLE (R d p).1.val (R d p).2)) →
      (run R D [[]]).2 ≤ 2 * b * D ∧
      (run R D [[]]).1.length ≤ b ∧
      ((run R D [[]]).1.any V = true ↔ ∃ w : Bits, w.length = D ∧ V w = true) := by
  sorry

end OMA.S_mo_441249
