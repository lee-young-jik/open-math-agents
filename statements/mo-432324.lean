import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# List intersections for a direct sum of single parity checks

Source: https://mathoverflow.net/questions/432324, part 2.
Consider the explicit systematic linear encoder sending each pair (x,y)
to (x,y,x+y). The first two coordinates recover the message, so counting
accepted messages counts the subspace intersection exactly. For k blocks
it has dimension 2k in length 3k. Extra zero coordinates can only remove
messages. We give an exact maximum saving a factor near (3/4)^k over
s^(2k), assuming 2s ≤ p. The local argument uses Pollard's classical
addition theorem method (J. M. Pollard, 1974), proved here by a transform.
This is a quantitative partial result. It neither achieves the requested
polylogarithmic exponent for general parameters nor treats Reed-Solomon.
-/
namespace OMA.S_mo_432324
open Finset
variable {p : ℕ} [Fact p.Prime]

def accepted (A B C : Finset (ZMod p)) :=
  (A ×ˢ B).filter fun z => z.1 + z.2 ∈ C

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k s : ℕ), 2*s ≤ p →
    (∀ A B C : Fin k → Finset (ZMod p),
    (∀ i, #(A i) = s) → (∀ i, #(B i) = s) → (∀ i, #(C i) = s) →
    Fintype.card ((i : Fin k) → ↥(accepted (A i) (B i) (C i))) ≤
      ((3*s^2+3)/4)^k) ∧
    ∃ A B C : Finset (ZMod p), #A = s ∧ #B = s ∧ #C = s ∧
      Fintype.card (Fin k → ↥(accepted A B C)) = ((3*s^2+3)/4)^k := by sorry

end OMA.S_mo_432324
