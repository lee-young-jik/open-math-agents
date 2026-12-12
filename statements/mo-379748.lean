import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# What information is hidden from a GAN discriminator?

Source: Turbo, https://mathoverflow.net/questions/379748
This formalizes question 1 for the original logarithmic GAN objective with
finite observations and full support. Fix a generator. Real and generated
samples have laws p and q on what the discriminator observes. At observation
i the two possible origins are in one information set, so the discriminator
must use the same action D i in both histories. The comparison game reveals
the origin and permits independent actions. Payoffs omit a common factor
of one half for equal priors.

We show a strict improvement with revealed origin, identify the unique
hidden-origin best response, and bound the cost of any deviation by
weighted square errors. We also give the generator's minimax guarantee
when it can match the real law. This concerns hidden sample origin, not
whether the players know each other's parameters or the complexity and
SGD issues in question 2. See Goodfellow et al., arXiv:1406.2661, Prop. 1.
-/
namespace OMA.S_mo_379748
open Real
noncomputable section

variable {A : Type} [Fintype A]

def law (p : A → ℝ) : Prop := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

def legal (D : A → ℝ) : Prop := ∀ i, 0 < D i ∧ D i < 1

def payoff (p q U V : A → ℝ) :=
  ∑ i, (p i * log (U i) + q i * log (1 - V i))

def best (p q : A → ℝ) := fun i => p i / (p i + q i)

theorem main : ∀ (A : Type) [Fintype A] (p q : A → ℝ), law p → law q →
    let B := best p q
    legal B ∧
    (∃ U V : A → ℝ, legal U ∧ legal V ∧ payoff p q B B < payoff p q U V) ∧
    (∀ D : A → ℝ, legal D →
      let gap := payoff p q B B - payoff p q D D
      (∑ i, (p i + q i) * (2 * (B i - D i)^2)) ≤ gap ∧
      gap ≤ (∑ i, (p i + q i) * (B i - D i)^2 / (D i * (1 - D i))) ∧
      (gap = 0 ↔ D = B)) ∧
    (∀ D : A → ℝ, legal D →
      payoff p p D D ≤ 2 * log (1/2) ∧ 2 * log (1/2) ≤ payoff p q B B) := by sorry

end
end OMA.S_mo_379748
