import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Geometry of weak typicality for real alphabets

Source: https://mathoverflow.net/questions/71614 (user16007)
This addresses the visualization question, including the two-user case.
Use natural logarithms and the closed tolerance convention. In general the
coordinatewise surprisal map pulls a slab back to the typical set. On the
original signal space a standard normal marginal gives a spherical shell.
For two standard normal marginals with correlation ρ, joint weak typicality
asks for both marginal tests and the joint density test. We identify all
three shells and quantify the resulting constraint on the empirical inner
product. For zero correlation, identical all-ones blocks pass even at zero
tolerance. Thus these tests alone need not force empirical orthogonality.

The Gaussian densities and their usual differential entropy constants are
given explicitly. The result is a finite-block geometric characterization,
not an achievability or capacity theorem for interference channels.
-/

namespace OMA.S_mo_71614
open Real
noncomputable section

def typical {n : ℕ} (lik : Fin n → ℝ) (h ε : ℝ) : Prop :=
  |-(log (∏ i, lik i)) / n - h| ≤ ε

def c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

def normal (x : ℝ) := c * exp (-(x^2) / 2)

def scale (ρ : ℝ) := (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹

def pair (ρ x y : ℝ) := scale ρ * exp (-(x^2 + y^2 - 2*ρ*x*y) / (2*(1-ρ^2)))

def gram {n : ℕ} (x y : Fin n → ℝ) := (∑ i, x i * y i) / n

def together {n : ℕ} (ρ ε : ℝ) (x y : Fin n → ℝ) : Prop :=
  typical (fun i => normal (x i)) (1/2 - log c) ε ∧
  typical (fun i => normal (y i)) (1/2 - log c) ε ∧
  typical (fun i => pair ρ (x i) (y i)) (1 - log (scale ρ)) ε

theorem main : ∀ n : ℕ, 0 < n →
    (∀ (p : ℝ → ℝ) (x : Fin n → ℝ) (h ε : ℝ), (∀ i, 0 < p (x i)) →
      (typical (fun i => p (x i)) h ε ↔
        |(∑ i, -log (p (x i))) - n*h| ≤ n*ε)) ∧
    (∀ (ρ ε : ℝ) (x y : Fin n → ℝ), ρ^2 < 1 →
      (together ρ ε x y ↔
        |gram x x - 1| ≤ 2*ε ∧ |gram y y - 1| ≤ 2*ε ∧
        |gram x x + gram y y - 2*ρ*gram x y - 2*(1-ρ^2)| ≤ 2*(1-ρ^2)*ε) ∧
      (together ρ ε x y → |ρ * (gram x y - ρ)| ≤ (3-ρ^2)*ε)) ∧
    ∃ x : Fin n → ℝ, together 0 0 x x ∧ gram x x = 1 := by sorry

end
end OMA.S_mo_71614
