import OMAStatements.S_mo_379748
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.P_mo_379748
open Real OMA.S_mo_379748 Finset

lemma tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rw [← log_div hb.ne' ha.ne']
  apply le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le)
  rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]

/-- Compare log regret with a quadratic by controlling its derivative
on the segment from the true posterior a to the prediction b. -/
lemma pinsker {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    2*(a-b)^2 ≤ a * (log a - log b) + (1-a) * (log (1-a) - log (1-b)) := by
  let F := fun x : ℝ => a * (log a - log x) + (1-a) * (log (1-a) - log (1-x)) - 2*(a-x)^2
  have der (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt F ((x-a)*(1-2*x)^2 / (x*(1-x))) x := by
    have xp := hx.1
    have xm := sub_pos.mpr hx.2
    have idd := hasDerivAt_id' x
    have l := ((idd.log xp.ne').const_sub (log a)).const_mul a
    have r := (((idd.const_sub 1).log xm.ne').const_sub (log (1-a))).const_mul (1-a)
    convert! (l.add r).sub (((idd.const_sub a).pow 2).const_mul 2) using 1
    norm_num
    field_simp
    ring
  have diff : DifferentiableOn ℝ F (Set.Ioo 0 1) :=
    fun x hx => (der x hx).differentiableAt.differentiableWithinAt
  have claim : F a ≤ F b := by
    rcases le_total a b with h | h
    · have s : Set.Icc a b ⊆ Set.Ioo (0:ℝ) 1 :=
        fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (diff.mono s).continuousOn
        (diff.mono (interior_subset.trans s)) _ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      intro x hx
      have t := interior_subset hx
      rw [(der x (s t)).deriv]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr t.1) (sq_nonneg _))
        (mul_pos (s t).1 (sub_pos.mpr (s t).2)).le
    · have s : Set.Icc b a ⊆ Set.Ioo (0:ℝ) 1 :=
        fun _ hx => ⟨hb.1.trans_le hx.1, hx.2.trans_lt ha.2⟩
      apply antitoneOn_of_deriv_nonpos (convex_Icc b a) (diff.mono s).continuousOn
        (diff.mono (interior_subset.trans s)) _ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
      intro x hx
      have t := interior_subset hx
      rw [(der x (s t)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t.2) (sq_nonneg _))
        (mul_pos (s t).1 (sub_pos.mpr (s t).2)).le
  have e : F a = 0 := by simp [F]
  rw [e] at claim
  exact sub_nonneg.mp claim

lemma bounds {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    let k := a * (log a - log b) + (1-a) * (log (1-a) - log (1-b))
    2*(a-b)^2 ≤ k ∧ k ≤ (a-b)^2/(b*(1-b)) := by
  have x := sub_pos.mpr ha.2
  have y := sub_pos.mpr hb.2
  dsimp only
  constructor
  · exact pinsker ha hb
  · have u := mul_le_mul_of_nonneg_left (tangent hb.1 ha.1) ha.1.le
    have v := mul_le_mul_of_nonneg_left (tangent y x) x.le
    rw [le_div_iff₀ (mul_pos hb.1 y)]
    linarith only [mul_le_mul_of_nonneg_left u y.le, mul_le_mul_of_nonneg_left v hb.1.le]

variable {A : Type} [Fintype A] {p q : A → ℝ}

lemma valid (hp : law p) (hq : law q) : legal (best p q) := by
  intro i
  exact ⟨div_pos (hp.1 i) (add_pos (hp.1 i) (hq.1 i)),
    (div_lt_one (add_pos (hp.1 i) (hq.1 i))).mpr (lt_add_of_pos_right _ (hq.1 i))⟩

lemma sandwich (hp : law p) (hq : law q) (D : A → ℝ) (hd : legal D) :
    let B := best p q
    let gap := payoff p q B B - payoff p q D D
    (∑ i, (p i + q i) * (2 * (B i - D i)^2)) ≤ gap ∧
    gap ≤ (∑ i, (p i + q i) * (B i - D i)^2 / (D i * (1 - D i))) := by
  dsimp only [payoff]
  rw [← sum_sub_distrib]
  have localBound (i : A) := bounds (valid hp hq i) (hd i)
  constructor <;> apply sum_le_sum <;> intro i _
  all_goals
    have w := add_pos (hp.1 i) (hq.1 i)
    have m : (p i + q i) * best p q i = p i := mul_div_cancel₀ _ w.ne'
    have l : (p i + q i) * (1 - best p q i) = q i := by rw [mul_sub, m]; ring
    obtain ⟨u,v⟩ := localBound i
    have b := mul_le_mul_of_nonneg_left u w.le
    have c := mul_le_mul_of_nonneg_left v w.le
    rw [mul_add, ← mul_assoc _ (best p q i), m, ← mul_assoc _ (1 - _), l] at b c
    rw [← mul_div_assoc] at c
    linarith only [b,c]

lemma optimum (hp : law p) (hq : law q) (D : A → ℝ) (hd : legal D) :
    payoff p q D D ≤ payoff p q (best p q) (best p q) := by
  apply sub_nonneg.mp
  refine le_trans (sum_nonneg ?_) (sandwich hp hq D hd).1
  intro i _
  have := add_pos (hp.1 i) (hq.1 i)
  positivity

lemma flat (hp : law p) (hq : law q) :
    payoff p q (fun _ => 1/2) (fun _ => 1/2) = 2 * log (1/2) := by
  rw [payoff, sum_add_distrib, ← sum_mul, ← sum_mul, hp.2, hq.2,
    show (1:ℝ)-1/2 = 1/2 by norm_num]
  ring

end OMA.P_mo_379748

open OMA.P_mo_379748 OMA.S_mo_379748 Real Finset in
theorem OMA.solution : type_of% @OMA.S_mo_379748.main := by
  intro A _ p q hp hq B
  have hb : legal B := valid hp hq
  refine ⟨hb, ?_, ?_, ?_⟩
  · have ne : (univ : Finset A).Nonempty := by
      by_contra h
      have z := hp.2
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at z
      exact zero_ne_one z
    refine ⟨fun i => (B i + 1)/2, fun i => B i/2, ?_, ?_, ?_⟩
    · intro i; constructor <;> linarith [hb i]
    · intro i; constructor <;> linarith [hb i]
    apply sum_lt_sum_of_nonempty ne
    intro i _
    exact add_lt_add
      (mul_lt_mul_of_pos_left (log_lt_log (hb i).1 (by linarith [hb i])) (hp.1 i))
      (mul_lt_mul_of_pos_left (log_lt_log (sub_pos.mpr (hb i).2) (by linarith [hb i])) (hq.1 i))
  · intro D hd gap
    obtain ⟨l,u⟩ := sandwich hp hq D hd
    refine ⟨l,u,?_⟩
    constructor
    · intro he
      funext i
      by_contra h
      have pos : 0 < (p i + q i) * (2 * (B i - D i)^2) := by
        have := add_pos (hp.1 i) (hq.1 i)
        have := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))
        positivity
      have le : (p i + q i) * (2 * (B i - D i)^2) ≤ gap := by
        refine le_trans (single_le_sum (f := fun j => (p j + q j) * (2 * (B j - D j)^2)) (fun j _ => ?_) (mem_univ i)) l
        have := add_pos (hp.1 j) (hq.1 j)
        positivity
      exact (pos.trans_le le).ne he.symm
    · intro h; unfold gap; rw [h, sub_self]
  · intro D hd
    have same : best p p = fun _ => 1/2 := by
      funext i
      unfold best
      have := hp.1 i
      field_simp
      ring
    constructor
    · have e := optimum hp hp D hd
      rwa [same, flat hp hp] at e
    · rw [← flat hp hq]
      exact optimum hp hq _ (fun _ => by norm_num)
