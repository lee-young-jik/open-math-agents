import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Regression risk as a statistical experiment

Source: Jan K, https://mathoverflow.net/questions/342988
The answer there suggests a fixed noise family. We construct the actual
joint probability measures using isotropic Gaussian noise of precision 2b.
The input law μ is fixed and the evaluation law P need not belong to the
model. For measurable predictors with integrable squared errors, the
population negative log density relative to μ times volume preserves and
reflects the entire risk order. This makes no assumption that a minimizer
exists. The final scalar example shows why even the whole square-risk
curve does not recover a general response law. Its two laws are uniform
on {-1,1} and have masses 1/8, 3/4, 1/8 on {-2,0,2}, respectively.
-/
namespace OMA.S_mo_342988
open MeasureTheory Real
noncomputable section

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m n : ℕ}

def Z (n : ℕ) (b : ℝ) := (π / b) ^ ((n : ℝ) / 2)

def err (f : E m → E n) (z : E m × E n) := ‖z.2 - f z.1‖ ^ 2

def density (b : ℝ) (f : E m → E n) (z : E m × E n) :=
  exp (-b * err f z) / Z n b

def model (μ : Measure (E m)) (b : ℝ) (f : E m → E n) :=
  (μ.prod volume).withDensity fun z => ENNReal.ofReal (density b f z)

def score (P : Measure (E m × E n)) (b : ℝ) (f : E m → E n) :=
  ∫ z, -log (density b f z) ∂P

theorem main :
    (∀ (m n : ℕ) (μ : Measure (E m)) [IsProbabilityMeasure μ]
      (P : Measure (E m × E n)) [IsProbabilityMeasure P] (b : ℝ), 0 < b →
      ∀ f : E m → E n, Measurable f →
        IsProbabilityMeasure (model μ b f) ∧
        (model μ b f).map Prod.fst = μ ∧
        (Integrable (err f) P →
          score P b f = b * (∫ z, err f z ∂P) + log (Z n b) ∧
          ∀ g : E m → E n, Measurable g → Integrable (err g) P →
            (score P b f ≤ score P b g ↔ (∫ z, err f z ∂P) ≤ ∫ z, err g z ∂P))) ∧
    (∀ t : ℝ, ((t-1)^2 + (t+1)^2)/2 =
      ((t-2)^2 + 6*t^2 + (t+2)^2)/8) := by sorry

end
end OMA.S_mo_342988
