import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Floor

/-!
# Dirichlet approximation in integral coordinates of a number field
Source: https://mathoverflow.net/questions/244263
Credit: @lee-young-jik

Use the permitted principal ideals J = q O_K. For any integral basis and
rational coordinates α the theorem gives a finite algorithm (a collision
among Q^n+1 samples) and a reduction to one short-vector call. In dimension
n+1 take the lattice vectors (q, Q^(n+1) (q α - m)), orient q nonnegatively
and ask for sup norm at most C Q^n, C < Q. Its determinant is Q^(n(n+1)).
The last implication verifies the output contract for such a call.
No Euclidean-domain assumption or black-box runtime assertion is needed.

For J the inverse condition is q x integral. The displayed embedding
bounds are coordinatewise, in units of the basis row sum. The gain over
the 1/q lattice scale is Q in the collision algorithm, Q/C for the short
vector. This does not require optimizing over nonprincipal ideals.
-/

open NumberField
namespace OMA.S_mo_244263

variable {n : ℕ}

def cell (Q : ℕ) (a : Fin n → ℚ) (j : ℕ) (i : Fin n) : ℤ :=
  ⌊(Q : ℚ) * Int.fract (j * a i)⌋

def diff (a : Fin n → ℚ) (j l : ℕ) (i : Fin n) : ℤ :=
  ⌊(j : ℚ) * a i⌋ - ⌊(l : ℚ) * a i⌋

def short (a : Fin n → ℚ) (Q C q : ℕ) (m : Fin n → ℤ) : Prop :=
  (q ≠ 0 ∨ ∃ i, m i ≠ 0) ∧ q ≤ C * Q^n ∧
    ∀ i, (Q : ℚ)^(n+1) * |q * a i - (m i : ℚ)| ≤ (C : ℚ)*Q^n

variable {K : Type} [Field K] [NumberField K]

def combine (b : Fin n → 𝓞 K) (a : Fin n → ℚ) : K :=
  ∑ i, (a i : K) * algebraMap (𝓞 K) K (b i)

def good (b : Fin n → 𝓞 K) (a : Fin n → ℚ) (Q C q : ℕ) (m : Fin n → ℤ) : Prop :=
  let x := combine b (fun i => (m i : ℚ) / q)
  0 < q ∧ q ≤ C*Q^n ∧
  Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ Module.finrank ℚ K ∧
  (∃ y : 𝓞 K, algebraMap (𝓞 K) K y = q * x) ∧
  ∀ σ : K →+* ℂ, ‖σ (combine b a - x)‖ ≤
    ((C : ℝ) / (q * (Q : ℝ))) * ∑ i, ‖σ (algebraMap (𝓞 K) K (b i))‖

theorem main : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
    (b : Fin n → 𝓞 K) (a : Fin n → ℚ) (Q : ℕ), 0 < Q →
    (∃ j l : ℕ, l < j ∧ j ≤ Q^n ∧ cell Q a j = cell Q a l) ∧
    (∀ j l : ℕ, l < j → j ≤ Q^n → cell Q a j = cell Q a l →
      good b a Q 1 (j-l) (diff a j l)) ∧
    (∀ (C q : ℕ) (m : Fin n → ℤ), C < Q → short a Q C q m → good b a Q C q m) := by
  sorry

end OMA.S_mo_244263
