import Mathlib

/-!
# Degenerate linear recurrences by power collisions
Source: https://mathoverflow.net/questions/199185
The characteristic polynomial is arbitrary monic over the integers. Work in
an algebraic closure of the rationals, since all its roots are algebraic.
The usual definition uses two distinct nonzero roots. The last equivalence
also covers the convention of counting two occurrences of a repeated root.

For background on cyclotomic tests for LRS degeneracy see
https://arxiv.org/abs/2403.08751. Our formulation asks for an exact gcd
compression of the entire power-collision relation, not a resultant.
The test uses one exponent computed from the number of distinct nonzero roots.
It also classifies collisions for every positive power by a finite divisor table.
-/

namespace OMA.S_mo_199185
open Polynomial
open scoped Classical

abbrev K := AlgebraicClosure ℚ

noncomputable def nz (f : ℤ[X]) : Multiset K :=
  (f.aroots K).filter fun x => x ≠ 0

noncomputable def nzRoots (f : ℤ[X]) : Finset K := (nz f).toFinset

/-- The number of ordered pairs of distinct nonzero roots bounds the totient. -/
noncomputable def budget (f : ℤ[X]) : ℕ :=
  (nzRoots f).card * (nzRoots f).card - (nzRoots f).card

/-- One finite cut-off for testing all orders at once. -/
noncomputable def period (f : ℤ[X]) : ℕ :=
  ((Finset.Icc 1 (2 * budget f)).filter fun j => j.totient ≤ budget f).lcm id

noncomputable def width (f : ℤ[X]) (n : ℕ) : ℕ :=
  ((nzRoots f).image fun x => x ^ n).card

def degenerate (f : ℤ[X]) : Prop :=
  ∃ x ∈ nzRoots f, ∃ y ∈ nzRoots f, x ≠ y ∧ ∃ n : ℕ, 0 < n ∧ (x / y) ^ n = 1

theorem main : ∀ f : ℤ[X], f.Monic →
    0 < period f ∧
    (∀ n : ℕ, 0 < n → ∀ x ∈ nzRoots f, ∀ y ∈ nzRoots f,
      (x ^ n = y ^ n ↔ x ^ (n.gcd (period f)) = y ^ (n.gcd (period f)))) ∧
    (degenerate f ↔ width f (period f) < (nzRoots f).card) ∧
    (degenerate f ∨ ¬ (nz f).Nodup ↔ width f (period f) < (nz f).card) := by
  sorry

end OMA.S_mo_199185
