import OMAStatements.S_mo_342988
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_342988
open MeasureTheory Real GaussianFourier OMA.S_mo_342988

variable {m n : ℕ} {b : ℝ}

lemma normalized (hb : 0 < b) (f : E m → E n) (x : E m) :
    ∫⁻ y : E n, ENNReal.ofReal (density b f (x,y)) = 1 := by
  have hz : 0 < Z n b := by unfold Z; positivity
  have mass : ∫ y : E n, density b f (x,y) = 1 := by
    unfold density err
    rw [integral_div, integral_sub_right_eq_self (fun u : E n => exp (-b * ‖u‖ ^ 2)) (f x),
        integral_rexp_neg_mul_sq_norm hb]
    simpa [E, Z] using div_self hz.ne'
  have hi := integrable_of_integral_eq_one mass
  rw [← ofReal_integral_eq_lintegral_ofReal hi, mass, ENNReal.ofReal_one]
  exact Filter.Eventually.of_forall fun y => (div_pos (exp_pos _) hz).le

lemma first (μ : Measure (E m)) [IsProbabilityMeasure μ] (hb : 0 < b)
    (f : E m → E n) (hf : Measurable f) :
    (model μ b f).map Prod.fst = μ := by
  have h : Measurable (fun z => ENNReal.ofReal (density b f z)) := by
    unfold density err
    fun_prop
  ext s hs
  rw [Measure.map_apply measurable_fst hs, model, withDensity_apply _ (measurable_fst hs),
    show (Prod.fst : E m × E n → E m) ⁻¹' s = s ×ˢ Set.univ by ext; simp,
    setLIntegral_prod _ h.aemeasurable]
  simp [normalized hb]

lemma affine (P : Measure (E m × E n)) [IsProbabilityMeasure P] (hb : 0 < b)
    (f : E m → E n) (hi : Integrable (err f) P) :
    score P b f = b * (∫ z, err f z ∂P) + log (Z n b) := by
  have hz : 0 < Z n b := by unfold Z; positivity
  have point (z : E m × E n) : -log (density b f z) = b * err f z + log (Z n b) := by
    rw [density, log_div (exp_pos _).ne' hz.ne', log_exp]
    ring
  unfold score
  simp_rw [point]
  rw [integral_add (hi.const_mul b) (integrable_const _), integral_const_mul, integral_const]
  simp [Measure.real]

end OMA.P_mo_342988

open OMA.P_mo_342988 OMA.S_mo_342988 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_342988.main := by
  constructor
  · intro m n μ _ P _ b hb f hf
    have e := first μ hb f hf
    refine ⟨⟨?_⟩, e, ?_⟩
    · have h := congrArg (fun ν : Measure (E m) => ν Set.univ) e
      simpa [Measure.map_apply measurable_fst] using h
    intro hi
    refine ⟨affine P hb f hi, ?_⟩
    intro g _ hg
    rw [affine P hb f hi, affine P hb g hg, add_le_add_iff_right, mul_le_mul_iff_right₀ hb]
  · intro t; ring
