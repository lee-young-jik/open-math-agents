import OMAStatements.S_mo_347210
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_347210
open OMA.S_mo_347210 Finset
noncomputable section
variable (R G : ℝ) (d : ℕ → ℕ)

lemma linear (n : ℕ) (a b : ℝ) (f g : History → ℝ) :
    avg R G d n (fun x => a * f x + b * g x) =
      a * avg R G d n f + b * avg R G d n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    funext x
    ring1

lemma scale (n : ℕ) (a : ℝ) (f : History → ℝ) :
    avg R G d n (fun x => a * f x) = a * avg R G d n f := by
  simpa using linear R G d n a 0 f f

lemma total {α : Type} [DecidableEq α] (n : ℕ) (S : Finset α) (f : α → History → ℝ) :
    avg R G d n (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, avg R G d n (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using scale R G d n 0 (fun _ => 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    rw [← ih]
    simpa using linear R G d n 1 1 (f i) (fun x => ∑ j ∈ S, f j x)

lemma past {n : ℕ} {S : Finset ℕ} (hs : S ⊆ range n) (x : History) (b : Bool) :
    ∏ i ∈ S, red (Function.update x n b) i = ∏ i ∈ S, red x i := by
  apply prod_congr rfl
  intro i hi
  simp [red, Function.update_of_ne (mem_range.mp (hs hi)).ne]

lemma absorb (x : History) (i : ℕ) (S : Finset ℕ) :
    red x i * ∏ j ∈ S, red x j = ∏ j ∈ insert i S, red x j := by
  by_cases hi : i ∈ S
  · rw [insert_eq_of_mem hi]
    by_cases h : x i = true
    · simp [red, h]
    · rw [prod_eq_zero hi (by simp [red, h]), mul_zero]
  · rw [prod_insert hi]

lemma expose (n : ℕ) (T : Finset ℕ) :
    avg R G d n (fun x => chance R G d n x * ∏ j ∈ T, red x j) =
      (R * avg R G d n (fun x => ∏ j ∈ T, red x j) +
      ∑ i ∈ arrived d n, avg R G d n (fun x => ∏ j ∈ insert i T, red x j)) /
      (R + G + (arrived d n).card) := by
  rw [← total R G d n _ (fun i x => ∏ j ∈ insert i T, red x j)]
  let a := (R + G + ((arrived d n).card : ℝ))⁻¹
  have e := linear R G d n (a*R) a (fun x => ∏ j ∈ T, red x j)
    (fun x => ∑ i ∈ arrived d n, ∏ j ∈ insert i T, red x j)
  simp only [chance, div_eq_mul_inv, mul_right_comm _ (_⁻¹), add_mul, sum_mul, absorb]
  convert e using 1
  · congr 1
    funext x
    dsimp [a]
    rw [← sum_mul]
    ring1
  · dsimp [a]
    ring1

lemma dropLast {n : ℕ} {S : Finset ℕ} (hs : S ⊆ range (n+1)) (h : n ∉ S) :
    S ⊆ range n := by
  intro i hi
  exact mem_range.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp (hs hi)))
    (fun e => h (e ▸ hi)))

lemma moment (n : ℕ) (S : Finset ℕ) (hs : S ⊆ range n) :
    avg R G d n (fun x => ∏ j ∈ S, red x j) = joint R G d n S := by
  induction n generalizing S with
  | zero =>
    have : S = ∅ := by simpa using hs
    simp [this, avg, joint]
  | succ n ih =>
    rw [avg, joint]
    split
    next h =>
      let T := S.erase n
      have ht : T ⊆ range n := dropLast ((erase_subset n S).trans hs) (notMem_erase _ _)
      have e (x : History) (b : Bool) :
          (∏ j ∈ S, red (Function.update x n b) j) =
            (if b then 1 else 0 : ℝ) * ∏ j ∈ T, red x j := by
        rw [← mul_prod_erase S _ h, past ht]
        simp [red, T]
      simp only [e, ↓reduceIte, Bool.false_eq_true, zero_mul, one_mul, mul_zero, add_zero]
      rw [expose, ih T ht]
      congr 2
      exact sum_congr rfl fun i hi => ih _ (insert_subset (mem_filter.mp hi).1 ht)
    next h =>
      have ht := dropLast hs h
      rw [← ih S ht]
      congr 1
      funext x
      rw [past ht, past ht]
      ring1

lemma pgf (n : ℕ) (S : Finset ℕ) (hs : S ⊆ range n) (z : ℝ) :
    avg R G d n (fun x => (1+z) ^ (S.filter fun i => x i).card) =
      ∑ T ∈ S.powerset, z ^ T.card * joint R G d n T := by
  have e (x : History) : (1+z) ^ (S.filter fun i => x i).card =
      ∑ T ∈ S.powerset, z ^ T.card * ∏ j ∈ T, red x j := by
    have h := prod_one_add (f := fun i => z * red x i) S
    simp only [prod_mul_distrib, prod_const] at h
    rw [← h, ← prod_const, prod_filter]
    apply prod_congr rfl
    intro i _
    cases hx : x i <;> simp [red, hx]
  simp_rw [e]
  rw [total R G d n _ (fun T x => z ^ T.card * ∏ j ∈ T, red x j)]
  apply sum_congr rfl
  intro T hT
  rw [scale, moment R G d n T ((mem_powerset.mp hT).trans hs)]

lemma falling (hR : 0 < R) (hG : 0 < G) (k : ℕ) :
    0 ≤ ordinary R G k ∧ ordinary R G (k+1) ≤ ordinary R G k := by
  have pos (j : ℕ) : 0 ≤ ordinary R G j := by
    induction j with
    | zero => simp [ordinary]
    | succ j ih => rw [ordinary]; positivity
  refine ⟨pos k, ?_⟩
  rw [ordinary, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hG.le (pos k)]

/-- Each already selected index that is available contributes a repeated
indicator. There are at most |T| such indices, with equality for no delay. -/
lemma account (hR : 0 < R) (hG : 0 < G) (T A : Finset ℕ) :
    R * ordinary R G T.card + (∑ i ∈ A, ordinary R G (insert i T).card) =
      (R + G + A.card) * ordinary R G (T.card+1) -
      ((T.card : ℝ) - (A ∩ T).card) * (ordinary R G T.card - ordinary R G (T.card+1)) := by
  let u := ordinary R G T.card
  let v := ordinary R G (T.card+1)
  have step : v * (R + G + T.card) = (R + T.card) * u := by
    unfold v u
    rw [ordinary, div_mul_cancel₀ _ (by positivity)]
  have each (i : ℕ) :
      ordinary R G (insert i T).card = v + if i ∈ T then u - v else 0 := by
    by_cases hi : i ∈ T
    · rw [insert_eq_of_mem hi, if_pos hi]
      unfold u
      ring1
    · rw [card_insert_of_notMem hi, if_neg hi, add_zero]
  simp_rw [each]
  rw [sum_add_distrib, sum_ite_mem A T (fun _ => u - v), sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  change R * u + (_ * v + _ * (u - v)) = _ * v - _ * (u - v)
  linarith only [step]

lemma compareJoint (hR : 0 < R) (hG : 0 < G) (n : ℕ) (S : Finset ℕ)
    (hs : S ⊆ range n) :
    joint R G d n S ≤ ordinary R G S.card ∧
      ((∀ i < n, d i = 1) → joint R G d n S = ordinary R G S.card) := by
  induction n generalizing S with
  | zero =>
    have : S = ∅ := by simpa using hs
    simp [this, joint, ordinary]
  | succ n ih =>
    rw [joint]
    split
    next h =>
      let T := S.erase n
      let A := arrived d n
      have ht : T ⊆ range n := dropLast ((erase_subset n S).trans hs) (notMem_erase _ _)
      have hc : S.card = T.card + 1 := (card_erase_add_one h).symm
      have sub (i) (hi : i ∈ A) : insert i T ⊆ range n := insert_subset (mem_filter.mp hi).1 ht
      have pos : 0 < R + G + (A.card : ℝ) := by positivity
      rw [hc]
      constructor
      · rw [div_le_iff₀ pos, mul_comm (ordinary _ _ _)]
        have q : ((A ∩ T).card : ℝ) ≤ T.card := by exact_mod_cast card_le_card inter_subset_right
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih T ht).1 hR.le)
          (sum_le_sum fun i hi => (ih _ (sub i hi)).1)) ?_
        rw [account R G hR hG T A]
        exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr q)
          (sub_nonneg.mpr (falling R G hR hG T.card).2))
      · intro hd
        have hd' : ∀ i < n, d i = 1 := fun i hi => hd i (Nat.lt_succ_of_lt hi)
        have inc : T ⊆ A := by
          intro i hi
          have e := mem_range.mp (ht hi)
          exact mem_filter.mpr ⟨ht hi, by rw [hd' i e]; exact e⟩
        rw [div_eq_iff pos.ne', (ih T ht).2 hd',
          sum_congr (s₂ := A) rfl (fun i hi => (ih _ (sub i hi)).2 hd'),
          account R G hR hG T A, inter_eq_right.mpr inc, sub_self, zero_mul, sub_zero, mul_comm]
    next h =>
      obtain ⟨le, eq⟩ := ih S (dropLast hs h)
      exact ⟨le, fun hd => eq fun i hi => hd i (Nat.lt_succ_of_lt hi)⟩

lemma chanceBounds (hR : 0 < R) (hG : 0 < G) (t : ℕ) (x : History) :
    0 ≤ chance R G d t x ∧ chance R G d t x ≤ 1 := by
  have h : ∑ i ∈ arrived d t, red x i ≤ ∑ _i ∈ arrived d t, (1 : ℝ) := by
    apply sum_le_sum
    intro i _
    cases hx : x i <;> simp [red, hx]
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have p : 0 ≤ ∑ i ∈ arrived d t, red x i := by
    apply sum_nonneg
    intro i _
    cases hx : x i <;> simp [red, hx]
  unfold chance
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

lemma monotoneAvg (hR : 0 < R) (hG : 0 < G) (n : ℕ) (f g : History → ℝ)
    (h : ∀ x, f x ≤ g x) : avg R G d n f ≤ avg R G d n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [avg, avg]
    apply ih
    intro x
    obtain ⟨ha, hb⟩ := chanceBounds R G d hR hG n x
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) ha)
      (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hb))

end
end OMA.P_mo_347210

open OMA.P_mo_347210 OMA.S_mo_347210 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_347210.main := by
  intro R G hR hG d _ n S hs
  have bound (z : ℝ) (hz : 0 ≤ z) :
      avg R G d n (fun x => (1 + z) ^ (S.filter fun i => x i).card) ≤
        ∑ T ∈ S.powerset, z ^ T.card * ordinary R G T.card := by
    rw [pgf R G d n S hs]
    exact sum_le_sum fun T ht => mul_le_mul_of_nonneg_left
      (compareJoint R G d hR hG n T ((mem_powerset.mp ht).trans hs)).1 (pow_nonneg hz _)
  refine ⟨pgf R G d n S hs, moment R G d n S hs, bound, ?_, compareJoint R G d hR hG n S hs⟩
  intro z k hz
  rw [le_div_iff₀ (by positivity), mul_comm, ← scale]
  refine le_trans (monotoneAvg R G d hR hG n _ _ ?_) (bound z hz)
  intro x
  split
  next h =>
    rw [mul_one]
    exact pow_le_pow_right₀ (by linarith) h
  next => rw [mul_zero]; positivity
