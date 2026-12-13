import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Numerical integration of the nonseparable exponential in the edit
Source: https://mathoverflow.net/questions/134019
Credit: @lee-young-jik

Use independent product-Laplace draws. The estimator does not integrate one
variable at a time. For every finite integral prove exact unbiasedness of
each importance weight and almost sure convergence of the averages. Finiteness
is essential as arbitrary real matrices in the question include divergent cases.
-/
namespace OMA.S_mo_134019
open MeasureTheory ProbabilityTheory Filter Topology

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def core {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Vec n) : ℝ :=
  -(∑ i, ∑ j, A i j * x i * x j) / 2 + ∑ i, b i * x i

noncomputable def target {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Vec n) : ℝ :=
  Real.exp (core A b x - ∑ i, |x i|)

noncomputable def density {n : ℕ} (x : Vec n) : ℝ :=
  ∏ i, (Real.exp (-|x i|) / 2)

noncomputable def law (n : ℕ) : Measure (Vec n) :=
  volume.withDensity (fun x => ENNReal.ofReal (density x))

noncomputable def weight {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Vec n) :=
  (2 : ℝ)^n * Real.exp (core A b x)

theorem main :
    ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (b : Vec n),
      IsProbabilityMeasure (law n) ∧
      (Integrable (weight A b) (law n) ↔ Integrable (target A b)) ∧
      (∫ x, weight A b x ∂law n) = (∫ x, target A b x) ∧
      (Integrable (target A b) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : ℕ → Ω → Vec n),
          (∀ i, IdentDistrib (X i) id μ (law n)) →
          (∀ i j, i ≠ j → IndepFun (X i) (X j) μ) →
          ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ =>
            (∑ i ∈ Finset.range m, weight A b (X i ω)) / m)
              atTop (𝓝 (∫ x, target A b x))) := by
  sorry
end OMA.S_mo_134019
