import OMAStatements.S_mo_71614
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_71614
open OMA.S_mo_71614 Real Finset

variable {n : ℕ}

lemma slab (hn : 0 < n) (p : ℝ → ℝ) (x : Fin n → ℝ) (h ε : ℝ)
    (hp : ∀ i, 0 < p (x i)) :
    typical (fun i => p (x i)) h ε ↔
      |(∑ i, -log (p (x i))) - n*h| ≤ n*ε := by
  have hpos : 0 < (n : ℝ) := by positivity
  rw [typical, log_prod (fun i _ => (hp i).ne'), sum_neg_distrib,
    div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos, mul_comm ε]

/-- Cancel the density normalization before comparing quadratic energies. -/
lemma energy (hn : 0 < n) (a d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (q : Fin n → ℝ) (b ε : ℝ) :
    typical (fun i => a * exp (-q i / d)) (b - log a) ε ↔
      |(∑ i, q i) / n - d*b| ≤ d*ε := by
  have h : -(log (∏ i, a * exp (-q i / d))) / n - (b - log a) =
      ((∑ i, q i) / n - d*b) / d := by
    rw [log_prod (fun i _ => (mul_pos ha (exp_pos _)).ne')]
    simp only [log_mul ha.ne' (exp_pos _).ne', log_exp, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div, sum_neg_distrib]
    field_simp
    ring
  rw [typical, h, abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm ε]

lemma shell (hn : 0 < n) (x : Fin n → ℝ) (ε : ℝ) :
    typical (fun i => normal (x i)) (1/2 - log c) ε ↔ |gram x x - 1| ≤ 2*ε := by
  have hp : 0 < c := by unfold c; positivity
  have e := energy hn c 2 hp (by norm_num) (fun i => x i ^ 2) (1/2) ε
  rw [show (2:ℝ)*(1/2) = 1 by norm_num] at e
  unfold normal gram
  simp only [sq] at e ⊢
  exact e

lemma geometry (hn : 0 < n) (ρ ε : ℝ) (x y : Fin n → ℝ) (hr : ρ^2 < 1) :
    together ρ ε x y ↔
      |gram x x - 1| ≤ 2*ε ∧ |gram y y - 1| ≤ 2*ε ∧
      |gram x x + gram y y - 2*ρ*gram x y - 2*(1-ρ^2)| ≤ 2*(1-ρ^2)*ε := by
  have h : 0 < 1 - ρ^2 := sub_pos.mpr hr
  have hp : 0 < scale ρ := by unfold scale; positivity
  rw [together, shell hn, shell hn]
  have e := energy hn (scale ρ) (2*(1-ρ^2)) hp (by positivity)
    (fun i => x i^2 + y i^2 - 2*ρ*x i*y i) 1 ε
  rw [show (∑ i, (x i^2 + y i^2 - 2*ρ*x i*y i)) / (n : ℝ) =
      gram x x + gram y y - 2*ρ*gram x y by
    simp only [gram, sq, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum,
      sub_div, add_div, mul_div_assoc], mul_one] at e
  exact and_congr_right fun _ => and_congr_right fun _ => e

end OMA.P_mo_71614

open OMA.P_mo_71614 OMA.S_mo_71614 in
theorem OMA.solution : type_of% @OMA.S_mo_71614.main := by
  intro n hn
  refine ⟨slab hn, ?_, ?_⟩
  · intro ρ ε x y hr
    refine ⟨geometry hn ρ ε x y hr, ?_⟩
    intro ht
    obtain ⟨a,b,c⟩ := (geometry hn ρ ε x y hr).mp ht
    rw [abs_le] at a b c ⊢
    constructor <;> linarith
  · let x : Fin n → ℝ := fun _ => 1
    have h : gram x x = 1 := by simp [gram, x, hn.ne']
    refine ⟨x, (geometry hn 0 0 x x (by norm_num)).mpr ?_, h⟩
    norm_num [h]
