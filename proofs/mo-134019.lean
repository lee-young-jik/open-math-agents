import OMAStatements.S_mo_134019

open OMA.S_mo_134019 MeasureTheory ProbabilityTheory Filter Topology Set

private lemma one_coord : (∫ x : ℝ, Real.exp (-|x|) / 2) = 1 := by
  have left : (∫ x : ℝ in Iic 0, Real.exp (-|x|)) = 1 := by
    rw [← integral_exp_Iic_zero]
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  have right : (∫ x : ℝ in Ioi 0, Real.exp (-|x|)) = 1 := by
    rw [← integral_exp_neg_Ioi_zero]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (mem_Ioi.mp hx)]
  have hl : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iic 0) := by
    by_contra h
    exact one_ne_zero (left.symm.trans (integral_undef h))
  have hr : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) := by
    by_contra h
    exact one_ne_zero (right.symm.trans (integral_undef h))
  have h := setIntegral_union (Iic_disjoint_Ioi (le_refl (0 : ℝ))) measurableSet_Ioi hl hr
  rw [Iic_union_Ioi, setIntegral_univ,left,right] at h
  rw [integral_div,h]
  norm_num

private lemma normalized (n : ℕ) : (∫ x : Vec n, density x) = 1 := by
  have h := integral_fintype_prod_eq_prod (E := fun _ : Fin n => ℝ)
    (μ := fun _ => volume) (fun _ x => Real.exp (-|x|) / 2)
  simp only [one_coord, Finset.prod_const_one] at h
  exact h

private lemma law_prob (n : ℕ) : IsProbabilityMeasure (law n) := by
  have h : Integrable (density (n := n)) := by
    by_contra he
    exact one_ne_zero ((normalized n).symm.trans (integral_undef he))
  have nn : 0 ≤ᵐ[volume] density (n := n) := by
    filter_upwards with x
    change 0 ≤ ∏ i, (Real.exp (-|x i|) / 2)
    exact Finset.prod_nonneg fun i _ => by positivity
  constructor
  unfold law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h nn, normalized, ENNReal.ofReal_one]

private lemma cancel_weight {n : ℕ} (A : Fin n → Fin n → ℝ) (b x : Vec n) :
    (ENNReal.ofReal (density x)).toReal • weight A b x = target A b x := by
  have pos : 0 < density x := Finset.prod_pos fun i _ => by positivity
  rw [ENNReal.toReal_ofReal pos.le, smul_eq_mul]
  unfold density weight target
  rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), ← Real.exp_add, sub_eq_add_neg, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_134019.main := by
  intro n A b
  have hm : Measurable (fun x : Vec n => ENNReal.ofReal (density x)) := by
    unfold density
    fun_prop
  have hf : ∀ᵐ x : Vec n ∂volume, ENNReal.ofReal (density x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable (weight A b) (law n) ↔ Integrable (target A b) := by
    unfold law
    rw [integrable_withDensity_iff_integrable_smul' hm hf]
    simp only [cancel_weight]
  have he : (∫ x, weight A b x ∂law n) = ∫ x, target A b x := by
    unfold law
    rw [integral_withDensity_eq_integral_toReal_smul hm hf]
    simp only [cancel_weight]
  refine ⟨law_prob n, hi, he, ?_⟩
  intro ht Ω mΩ μ hμ X hx hind
  have hw : Measurable (weight A b) := by
    unfold weight core
    fun_prop
  have hd (i : ℕ) : IdentDistrib (weight A b ∘ X i) (weight A b) μ (law n) :=
    (hx i).comp hw
  rw [← he, ← (hd 0).integral_eq]
  exact strong_law_ae_real (fun i => weight A b ∘ X i)
    ((hd 0).integrable_iff.mpr (hi.mpr ht))
    (fun i j hij => (hind i j hij).comp hw hw)
    (fun i => (hd i).trans (hd 0).symm)
