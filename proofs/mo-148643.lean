import OMAStatements.S_mo_148643
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

open Finset OMA.S_mo_148643
open scoped Classical
variable {n m k : ℕ} (v : Fin m → (Fin k ↪ Fin n)) (b : Fin m → Fin k → Bool)

private def covered (l : List (Fin m)) (x : Fin n → Bool) : Prop :=
  ∀ j, bad v b j x → j ∈ l

private lemma repair (i : Fin m) (l : List (Fin m)) (x : Fin n → Bool)
    (hx : covered v b (i::l) x) (y : Fin k → Bool) (hy : y ≠ b i) :
    covered v b ((neighbors v i).toList ++ l) (Function.extend (v i) y x) := by
  intro j hj
  by_cases e : j = i
  · subst j
    exact (hy (funext fun a => by
      simpa only [Function.comp_apply, (v i).injective.extend_apply] using congrFun hj a)).elim
  by_cases h : ∃ a c, v j a = v i c
  · exact List.mem_append_left _ (Finset.mem_toList.mpr
      (mem_filter.mpr ⟨mem_univ _, e, h⟩))
  have old : bad v b j x := by
    funext a
    have h' : ¬∃ c, v i c = v j a := fun ⟨c,hc⟩ => h ⟨a,c,hc.symm⟩
    simpa only [Function.comp_apply, Function.extend_apply' y x _ h'] using congrFun hj a
  exact List.mem_append_right _ ((List.mem_cons.mp (hx j old)).resolve_left e)

private lemma nn (_hk : 0 < k) (t : ℕ) (l : List (Fin m)) (x : Fin n → Bool) :
    0 ≤ failure v b t l x := by
  induction t generalizing l x with
  | zero => rw [OMA.S_mo_148643.failure]; split <;> norm_num
  | succ t ih =>
    cases l with
    | nil => rw [OMA.S_mo_148643.failure]; split <;> norm_num
    | cons i l =>
      rw [OMA.S_mo_148643.failure]
      split
      · exact div_nonneg (sum_nonneg fun _ _ => ih _ _) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
      · apply ih

private lemma undo (i : Fin m) (s : Finset (Fin n → Bool))
    (hs : ∀ x ∈ s, bad v b i x) (f : (Fin n → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (l : List (Fin m)) (hc : ∀ x ∈ s, covered v b (i::l) x) :
    (∑ x ∈ s, ∑ y ∈ univ.erase (b i), f (Function.extend (v i) y x)) ≤
      ∑ z ∈ univ.filter (covered v b ((neighbors v i).toList ++ l)), f z := by
  let P := s ×ˢ univ.erase (b i)
  let R := fun p : (Fin n → Bool) × (Fin k → Bool) => Function.extend (v i) p.2 p.1
  have hin : Set.InjOn R (P : Set _) := by
    rintro ⟨x,y⟩ hx ⟨x',y'⟩ hx' eq
    change Function.extend (v i) y x = Function.extend (v i) y' x' at eq
    apply Prod.ext
    · funext a
      by_cases ha : ∃ c, v i c = a
      · obtain ⟨c,rfl⟩ := ha
        exact congrFun ((hs x (mem_product.mp hx).1).trans (hs x' (mem_product.mp hx').1).symm) c
      · simpa only [Function.extend_apply' y x _ ha, Function.extend_apply' y' x' _ ha] using congrFun eq a
    · funext a
      simpa only [(v i).injective.extend_apply] using congrFun eq (v i a)
  have sub : P.image R ⊆ univ.filter (covered v b ((neighbors v i).toList ++ l)) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _, repair v b i l x (hc x (mem_product.mp hp).1)
      y (mem_erase.mp (mem_product.mp hp).2).1⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := f) sub (fun a _ _ => hf a)
  rw [sum_image hin, sum_product] at h
  exact h

private lemma den (hk : 0 < k) : 0 < (2:ℝ)^k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) hk.ne')

private lemma total (hk : 0 < k) (z q : ℝ) (hz : 1 ≤ z) (hq : 0 < q)
    (step : ∀ i, q * (1 + z^(neighbors v i).card / (2^k - 1)) ≤ z)
    (t : ℕ) (l : List (Fin m)) :
    (∑ x ∈ univ.filter (covered v b l), failure v b t l x) ≤ 2^n * z^l.length / q^t := by
  have hz0 : 0 < z := by linarith
  induction t generalizing l with
  | zero =>
    calc
      _ ≤ ∑ _x : Fin n → Bool, (1:ℝ) := by
        rw [sum_filter]
        apply sum_le_sum
        intro x _
        split
        · rw [OMA.S_mo_148643.failure]; split <;> norm_num
        · norm_num
      _ = (2:ℝ)^n := by simp
      _ ≤ _ := by
        rw [pow_zero, div_one]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)
  | succ t ih =>
    cases l with
    | nil =>
      have he : (∑ x ∈ univ.filter (covered v b []), failure v b (t+1) [] x) = 0 := by
        apply sum_eq_zero
        intro x hx
        have hc := (mem_filter.mp hx).2
        have h : solves v b x := fun j hj => List.not_mem_nil (hc j hj)
        simp [OMA.S_mo_148643.failure, h]
      rw [he]; positivity
    | cons i l =>
      let s := univ.filter (covered v b (i::l))
      let next := (neighbors v i).toList ++ l
      have good : (∑ x ∈ s.filter (fun x => ¬bad v b i x), failure v b (t+1) (i::l) x)
          ≤ 2^n * z^l.length / q^t := by
        refine le_trans ?_ (ih l)
        have sub : s.filter (fun x => ¬bad v b i x) ⊆ univ.filter (covered v b l) := by
          intro x hx
          obtain ⟨h,hb⟩ := mem_filter.mp hx
          refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
          exact (List.mem_cons.mp ((mem_filter.mp h).2 j hj)).resolve_left
            (fun e => hb (e ▸ hj))
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn v b hk t l x))
        apply sum_le_sum
        intro x hx
        exact le_of_eq (by rw [OMA.S_mo_148643.failure, if_neg (mem_filter.mp hx).2])
      have fail : (∑ x ∈ s.filter (bad v b i), failure v b (t+1) (i::l) x) ≤
          (2^n * z^next.length / q^t) / (2^k - 1) := by
        have h := undo v b i (s.filter (bad v b i)) (fun _ hx => (mem_filter.mp hx).2)
          (failure v b t next) (nn v b hk t next) l
          (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
        refine le_trans ?_ (div_le_div_of_nonneg_right (h.trans (ih next)) (den hk).le)
        rw [sum_div]
        apply sum_le_sum
        intro x hx
        exact le_of_eq (by rw [OMA.S_mo_148643.failure, if_pos (mem_filter.mp hx).2])
      rw [← sum_filter_add_sum_filter_not s (bad v b i)]
      refine le_trans (add_le_add fail good) ?_
      simp only [next, List.length_append, length_toList, List.length_cons, pow_add, pow_one]
      apply (le_div_iff₀ (by positivity : 0 < q^t*q)).mpr
      calc
        _ = (2:ℝ)^n * z^l.length * (q * (1 + z^(neighbors v i).card / (2^k - 1))) := by
          have hd := den hk
          field_simp
          <;> ring
        _ ≤ _ := by
          rw [← mul_assoc ((2:ℝ)^n) (z^l.length) z]
          exact mul_le_mul_of_nonneg_left (step i) (by positivity)

private lemma params (hk : 0 < k) (hd : ∀ i, 4 * (neighbors v i).card ≤ 2^k) :
    ∃ z : ℝ, 1 ≤ z ∧ z ≤ 4 ∧ ∀ i,
      (1 + 1/(24*((m:ℝ)+1))) * (1 + z^(neighbors v i).card / (2^k-1)) ≤ z := by
  let D := min m (2^k / 4)
  have cap (i : Fin m) : (neighbors v i).card ≤ D := by
    exact le_min (by simpa using (card_le_univ (neighbors v i))) (by have := hd i; omega)
  have hq : 1/(24*((m:ℝ)+1)) ≤ 1/24 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  by_cases h0 : D = 0
  · refine ⟨4, by norm_num, le_rfl, fun i => ?_⟩
    rw [show (neighbors v i).card = 0 by have := cap i; omega, pow_zero]
    have h2 : (2:ℝ)^1 ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hk
    have h3 : 1 / ((2:ℝ)^k - 1) ≤ 1 := (div_le_iff₀ (den hk)).mpr (by linarith)
    have h4 := den hk
    nlinarith [mul_le_mul hq h3 (by positivity) (by norm_num : (0:ℝ) ≤ 1/24)]
  have hD : (1:ℝ) ≤ D := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
  have hM : (D:ℝ) ≤ m := by exact_mod_cast (min_le_left m (2^k/4))
  have hK : 4*(D:ℝ) ≤ (2:ℝ)^k := by
    have a : D ≤ 2^k/4 := min_le_right _ _
    exact_mod_cast (show 4*D ≤ 2^k by omega)
  have pos : (0:ℝ) < D := by linarith
  let z := 1 + 1/(D:ℝ)
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  refine ⟨z, hz, ?_, fun i => ?_⟩
  · unfold z
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hD]
  have hpow : z^(neighbors v i).card ≤ 11/4 := by
    calc
      _ ≤ z^D := pow_le_pow_right₀ hz (cap i)
      _ ≤ Real.exp (1/D)^D := by
        apply pow_le_pow_left₀ (by linarith) _ _
        simpa [z, add_comm] using Real.add_one_le_exp (1/(D:ℝ))
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div, div_self pos.ne']
      _ ≤ _ := by linarith [Real.exp_one_lt_d9]
  have hd' : 0 < 4*(D:ℝ)-1 := by linarith
  calc
    _ ≤ (1+1/(24*(D:ℝ))) * (1+(11/4)/(4*(D:ℝ)-1)) := by
      have hz0 : 0 < z := by linarith
      have hd0 := den hk
      gcongr <;> first | positivity | linarith
    _ ≤ z := by
      unfold z
      have hd2 : 0 < (D:ℝ)*4-1 := by linarith
      field_simp
      nlinarith

private lemma impossible (hk : 0 < k) (h : ¬∃ x, solves v b x)
    (t : ℕ) (l : List (Fin m)) (x : Fin n → Bool) : failure v b t l x = 1 := by
  have none (y) : ¬solves v b y := fun hy => h ⟨y,hy⟩
  induction t generalizing l x with
  | zero => simp [OMA.S_mo_148643.failure, none]
  | succ t ih =>
    cases l with
    | nil => simp [OMA.S_mo_148643.failure, none]
    | cons i l =>
      rw [OMA.S_mo_148643.failure]
      split
      · simp only [ih, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [Nat.cast_sub (one_le_pow₀ (by norm_num)), Nat.cast_one, Nat.cast_pow,
          Nat.cast_ofNat, div_self (den hk).ne']
      · exact ih _ _

theorem OMA.solution : type_of% @OMA.S_mo_148643.main := by
  constructor
  · intro n m k hk v b hd
    obtain ⟨z, hz, hu, step⟩ := params v hk hd
    let q := 1 + 1/(24*((m:ℝ)+1))
    have hq : 0 < q := by unfold q; positivity
    have hbig : 2 * z^m ≤ q^budget m := by
      have hbase : (2:ℝ) ≤ q^(24*(m+1)) := by
        unfold q
        have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(24*((m:ℝ)+1)) by
          linarith [show (0:ℝ) ≤ 1/(24*((m:ℝ)+1)) by positivity]) (24*(m+1))
        push_cast at h
        refine le_trans ?_ h
        field_simp
        <;> linarith
      rw [budget, pow_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hbase (2*m+1))
      rw [pow_succ, pow_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by norm_num; exact hu : z ≤ (2:ℝ)^2) m)
        (by norm_num)
    have h := total v b hk z q hz hq step (budget m) univ.toList
    have all : (univ.filter (covered v b univ.toList)) = univ := by
      ext x
      simp [covered]
    rw [all, length_toList, card_univ, Fintype.card_fin] at h
    have bound : (∑ x, failure v b (budget m) univ.toList x) ≤ (2:ℝ)^n / 2 := by
      refine h.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_)
      nlinarith [mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ (2:ℝ)^n)]
    refine ⟨?_, bound⟩
    by_contra hn
    simp only [impossible v b hk hn, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at bound
    linarith [show (0:ℝ) < 2^n by positivity]
  · refine ⟨fun _ => Function.Embedding.refl _, fun i _ => decide (i = 0), ?_, ?_⟩
    · intro i
      have h : (neighbors (fun _ : Fin 2 => Function.Embedding.refl (Fin 1)) i) ⊆
          univ.erase i := by
        intro j hj
        exact mem_erase.mpr ⟨(mem_filter.mp hj).2.1, mem_univ _⟩
      have hh := card_le_card h
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hh
      omega
    · rintro ⟨x,h⟩
      cases hx : x 0 with
      | true => exact h 0 (by funext j; fin_cases j; simp [hx])
      | false => exact h 1 (by funext j; fin_cases j; simp [hx])
