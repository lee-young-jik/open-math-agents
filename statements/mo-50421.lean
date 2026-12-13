import Mathlib

/-!
# Which real analytic germs can be characterized by differential equations?
Source: https://mathoverflow.net/questions/50421

The post leaves the language of equations open. We give a dichotomy.
With arbitrary analytic forcing, a first-order initial value problem suffices.
But no countable library of smooth explicit finite-dimensional ODE systems
covers all real analytic germs, even with arbitrary real initial states and
smooth observations. A clock and finitely many real parameters can be
included as state coordinates with derivatives one and zero respectively.
This strengthens the counting idea of MO answer 50433 for this regular
model: each template now permits uncountably many choices. No claim is
made about singular implicit equations as a class.
-/

namespace OMA.S_mo_50421

open Filter Topology ContDiff

abbrev State (d : ℕ) := Fin d → ℝ

def Realizes {d : ℕ} (V : State d → State d) (H : State d → ℝ)
    (f : ℝ → ℝ) : Prop :=
  ∃ x : ℝ → State d, (∀ᶠ t in 𝓝 0, HasDerivAt x (V (x t)) t) ∧
    f =ᶠ[𝓝 0] H ∘ x

theorem main :
    (∀ f : ℝ → ℝ, AnalyticAt ℝ f 0 →
      ∃ b : ℝ → ℝ, AnalyticAt ℝ b 0 ∧ (∀ᶠ t in 𝓝 0, HasDerivAt f (b t) t) ∧
        ∀ g : ℝ → ℝ, AnalyticAt ℝ g 0 → g 0 = f 0 →
          (∀ᶠ t in 𝓝 0, HasDerivAt g (b t) t) → g =ᶠ[𝓝 0] f) ∧
    (∀ (d : ℕ → ℕ) (V : ∀ i, State (d i) → State (d i)) (H : ∀ i, State (d i) → ℝ),
      (∀ i, ContDiff ℝ ∞ (V i)) → (∀ i, ContDiff ℝ ∞ (H i)) →
      ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ ∀ i, ¬ Realizes (V i) (H i) f) := by
  sorry

end OMA.S_mo_50421
