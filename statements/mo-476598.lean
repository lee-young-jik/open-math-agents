import Mathlib

/-!
# The stationary residue equation for accelerated Collatz
Source: https://mathoverflow.net/questions/476598

We answer the reformulation question (the stationary equation in the second
half of the post). This is an equivalence, not a proof of Collatz. Related
analytic approaches include Berg and Meinardus, "The 3n+1 Collatz problem
and functional equations", and https://arxiv.org/abs/2510.06736.

Fix the passive parameter y. Write x = u³ and w = exp(2πi/3), or its
conjugate. Multiply through by u² to remove the singular denominator.
The two arguments ±exp(πi/3)u² are ±w²u² in reverse order. We require
the Taylor expansion on the open disc as in the question. Normalization
a₀ = 1 is essential by linearity. Indices are shifted by one: index n
represents the positive integer n+1. The theorem also classifies every
stationary Taylor series without normalization.
-/

namespace OMA.S_mo_476598

def step (n : ℕ) : ℕ :=
  if n % 2 = 1 then n / 2
  else if n % 4 = 0 then 3 * (n / 4)
  else 6 * (n / 4) + 4

def Taylor (a : ℕ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => a n * z ^ n) (g z)

def Stationary (w : ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ < 1 →
    u ^ 2 * g (u ^ 3) =
      u ^ 5 * g (u ^ 6) +
      u ^ 2 / 3 * (g (u ^ 4) + g (w * u ^ 4) + g (w ^ 2 * u ^ 4)) +
      (g (u ^ 2) + g (-u ^ 2) +
        w * (g (w ^ 2 * u ^ 2) + g (-(w ^ 2) * u ^ 2)) +
        w ^ 2 * (g (w * u ^ 2) + g (-w * u ^ 2))) / 6

theorem main : ∀ w : ℂ, IsPrimitiveRoot w 3 →
    (∀ a g, Taylor a g → (Stationary w g ↔ ∀ n, a n = a (step n))) ∧
    ((∀ n : ℕ, ∃ k : ℕ, step^[k] n = 0) ↔
      ∀ a g, Taylor a g → a 0 = 1 →
        (Stationary w g ↔ ∀ z : ℂ, ‖z‖ < 1 → g z = (1 - z)⁻¹)) := by
  sorry

end OMA.S_mo_476598
