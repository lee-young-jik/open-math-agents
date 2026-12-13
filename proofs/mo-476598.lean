import OMAStatements.S_mo_476598

open OMA.S_mo_476598 FormalMultilinearSeries

private theorem series_at {a g} (h : Taylor a g) :
    HasFPowerSeriesAt g (ofScalars ℂ a) 0 := by
  have ht := (h (1/2) (by norm_num)).summable.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨↑(1/2 : NNReal), le_radius_of_bound _ C ?_, by positivity, ?_⟩
  · intro n
    have hb := hC (Set.mem_range_self n)
    simpa [ofScalars_norm, norm_mul, norm_pow] using hb
  · intro z hz
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hz
    have hz' : ‖z‖ < 1 := by
      rw [← ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
      exact hz.trans (by norm_num)
    simpa [ofScalars_apply_eq, mul_comm] using h z hz'

private theorem unique_coeff {a b g} (ha : Taylor a g) (hb : Taylor b g) : a = b :=
  (ofScalars_series_eq_iff ℂ a b).mp
    ((series_at ha).eq_formalMultilinearSeries (series_at hb))

private noncomputable def spread (k r : ℕ) (a : ℕ → ℂ) (m : ℕ) : ℂ :=
  if k * (m / k) + r = m then a (m / k) else 0

private theorem lift_sum {k r : ℕ} (hr : r < k) {a : ℕ → ℂ} {z v : ℂ}
    (h : HasSum (fun n => a n * (z ^ k) ^ n) v) :
    HasSum (fun n => spread k r a n * z ^ n) (z ^ r * v) := by
  have hi : Function.Injective (fun n : ℕ => k * n + r) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (Nat.add_right_cancel hij)
  refine (hi.hasSum_iff ?_).mp ?_
  · intro m hm
    have hn : k * (m / k) + r ≠ m := fun e => hm ⟨_, e⟩
    simp [spread, hn]
  · apply (h.mul_left (z ^ r)).congr_fun
    intro n
    have e : (k * n + r) / k = n := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
    simp [spread, e, pow_add, pow_mul]
    ring

private theorem filters {w : ℂ} (hw : IsPrimitiveRoot w 3) (n : ℕ) :
    (1 + w ^ n + (w ^ 2) ^ n = if n % 3 = 0 then 3 else 0) ∧
    (1 + (-1 : ℂ) ^ n + w * ((w ^ 2) ^ n + (-(w ^ 2)) ^ n) +
      w ^ 2 * (w ^ n + (-w) ^ n) = if n % 6 = 4 then 6 else 0) := by
  have h3 := hw.pow_eq_one
  have h2 : w ^ 2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w ^ 2 + w + 1) * (w - 1) = 0 by
      linear_combination h3)).resolve_right
    exact sub_ne_zero.mpr (hw.ne_one (by decide))
  have red (x : ℂ) (hx : x ^ 6 = 1) : x ^ n = x ^ (n % 6) := by
    conv => lhs; rw [← Nat.mod_add_div n 6, pow_add, pow_mul, hx, one_pow, mul_one]
  simp only [show (-(w ^ 2)) ^ n = (-1 : ℂ)^n * (w ^ 2)^n by rw [← mul_pow, neg_one_mul], show (-w)^n = (-1 : ℂ)^n * w^n by rw [← mul_pow, neg_one_mul], show (w ^ 2) ^ n = (w ^ n) ^ 2 by rw [← pow_mul, Nat.mul_comm, pow_mul],
    red w (by rw [show 6 = 3 * 2 by rfl, pow_mul, h3, one_pow]), red (-1) (by norm_num)]
  rw [show n % 3 = n % 6 % 3 by omega]
  have hlt := Nat.mod_lt n (by decide : 0 < 6)
  generalize n % 6 = j at *
  interval_cases j <;> norm_num <;> grind

private theorem regroup (a : ℕ → ℂ) (m : ℕ) :
    spread 3 2 (a ∘ step) m =
    spread 6 5 a m +
    spread 4 2 (fun i => if i % 3 = 0 then a i else 0) m +
    spread 2 0 (fun i => if i % 6 = 4 then a i else 0) m := by
  simp only [spread, Function.comp_apply, step]
  split_ifs <;> try omega
  all_goals simp only [zero_add, add_zero] <;> congr 1 <;> omega

private noncomputable def rhs (w : ℂ) (g : ℂ → ℂ) (u : ℂ) : ℂ :=
  u ^ 5 * g (u ^ 6) +
    u ^ 2 / 3 * (g (u ^ 4) + g (w * u ^ 4) + g (w ^ 2 * u ^ 4)) +
    (g (u ^ 2) + g (-u ^ 2) +
      w * (g (w ^ 2 * u ^ 2) + g (-(w ^ 2) * u ^ 2)) +
      w ^ 2 * (g (w * u ^ 2) + g (-w * u ^ 2))) / 6

private theorem transformed {w : ℂ} (hw : IsPrimitiveRoot w 3)
    {a g} (h : Taylor a g) : Taylor (spread 3 2 (a ∘ step)) (rhs w g) := by
  intro u hu
  have hw' := Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one (by decide)
  have hp (k : ℕ) (hk : k ≠ 0) : ‖u ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hu hk
  have h4 := hp 4 (by decide)
  have h2 := hp 2 (by decide)
  have ha : HasSum (fun i => (if i % 3 = 0 then a i else 0) * (u ^ 4) ^ i)
      ((g (u ^ 4) + g (w * u ^ 4) + g (w ^ 2 * u ^ 4)) / 3) := by
    apply ((((h _ h4).add (h (w * u ^ 4) (by rwa [norm_mul, hw', one_mul]))).add
      (h (w ^ 2 * u ^ 4) (by rwa [norm_mul, norm_pow, hw', one_pow, one_mul]))).div_const 3).congr_fun
    intro n
    simp only [mul_pow]
    have e := (filters hw n).1
    split_ifs at e ⊢ <;> linear_combination -(a n * (u ^ 4) ^ n / 3) * e
  have hb : HasSum (fun i => (if i % 6 = 4 then a i else 0) * (u ^ 2) ^ i)
      ((g (u ^ 2) + g (-u ^ 2) +
       w * (g (w ^ 2 * u ^ 2) + g (-(w ^ 2) * u ^ 2)) +
       w ^ 2 * (g (w * u ^ 2) + g (-w * u ^ 2))) / 6) := by
    have hq : ‖w ^ 2 * u ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hw', one_pow, one_mul]
    have ht : ‖w * u ^ 2‖ < 1 := by rwa [norm_mul, hw', one_mul]
    have p := (h _ h2).add (h (-u ^ 2) (by rwa [norm_neg]))
    have q := ((h _ hq).add (h (-(w ^ 2) * u ^ 2) (by rwa [neg_mul, norm_neg]))).mul_left w
    have t := ((h _ ht).add (h (-w * u ^ 2) (by rwa [neg_mul, norm_neg]))).mul_left (w ^ 2)
    apply (((p.add q).add t).div_const 6).congr_fun
    intro n
    rw [show (-u ^ 2) ^ n = (-1 : ℂ) ^ n * (u ^ 2) ^ n by rw [← mul_pow, neg_one_mul]]
    simp only [mul_pow]
    have e := (filters hw n).2
    split_ifs at e ⊢ <;> linear_combination -(a n * (u ^ 2) ^ n / 6) * e
  have s := ((lift_sum (by decide : 5 < 6) (h _ (hp 6 (by decide)))).add
    (lift_sum (by decide : 2 < 4) ha)).add (lift_sum (by decide : 0 < 2) hb)
  simp only [regroup, add_mul, rhs]
  convert! s using 1
  ring

private theorem classify {w : ℂ} (hw : IsPrimitiveRoot w 3)
    {a g} (h : Taylor a g) : Stationary w g ↔ ∀ n, a n = a (step n) := by
  have hs := transformed hw h
  have ht : Taylor (spread 3 2 a) (fun u => u ^ 2 * g (u ^ 3)) := by
    intro u hu
    exact lift_sum (by decide : 2 < 3) (h _ (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hu (by decide)))
  constructor
  · intro e n
    have hr : Taylor (spread 3 2 a) (rhs w g) := by
      intro u hu
      rw [show rhs w g u = u ^ 2 * g (u ^ 3) from (e u hu).symm]
      exact ht u hu
    have eq := congrFun (unique_coeff hr hs) (3 * n + 2)
    simpa [spread, show (3 * n + 2) / 3 = n by omega] using eq
  · intro e u hu
    have eq : a ∘ step = a := funext fun i => (e i).symm
    rw [eq] at hs
    exact (ht u hu).unique (hs u hu)

private theorem geom : Taylor (fun _ => 1) (fun z => (1 - z)⁻¹) := by
  intro z hz
  simpa using hasSum_geometric_of_norm_lt_one hz

private theorem all_ones {a g} (h : Taylor a g) :
    (∀ z : ℂ, ‖z‖ < 1 → g z = (1 - z)⁻¹) ↔ ∀ n, a n = 1 := by
  constructor
  · intro e n
    have ht : Taylor a (fun z => (1 - z)⁻¹) := by
      intro z hz
      simpa only [e z hz] using h z hz
    exact congrFun (unique_coeff ht geom) n
  · intro e z hz
    rw [show a = fun _ => 1 from funext e] at h
    exact (h z hz).unique (geom z hz)

theorem OMA.solution : type_of% @OMA.S_mo_476598.main := by
  classical
  intro w hw
  refine ⟨fun _ _ h => classify hw h, ?_⟩
  constructor
  · intro reach a g h ha
    rw [classify hw h, all_ones h]
    constructor
    · intro inv n
      obtain ⟨k, hk⟩ := reach n
      have aux (i : ℕ) : a (step^[i] n) = a n := by
        induction i with
        | zero => rfl
        | succ i ih => rw [Function.iterate_succ_apply', ← inv, ih]
      rw [← aux k, hk, ha]
    · intro e n
      rw [e n, e (step n)]
  · intro unq
    let R (i : ℕ) := ∃ k : ℕ, step^[k] i = 0
    have stable (i : ℕ) : R i ↔ R (step i) := by
      constructor
      · rintro ⟨_ | k, hk⟩
        · change i = 0 at hk
          subst i
          exact ⟨0, rfl⟩
        · exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    let a : ℕ → ℂ := fun i => if R i then 1 else 0
    let g : ℂ → ℂ := fun z => ∑' i, a i * z ^ i
    have h : Taylor a g := by
      intro z hz
      apply Summable.hasSum
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) ?_
      intro i
      unfold a
      split <;> simp [norm_pow, pow_nonneg (norm_nonneg z)]
    have ha : a 0 = 1 := if_pos (show R 0 from ⟨0, rfl⟩)
    have inv : ∀ i, a i = a (step i) := by
      intro i
      unfold a
      rw [stable i]
    have e := (all_ones h).mp ((unq a g h ha).mp ((classify hw h).mpr inv))
    intro i
    by_contra hn
    have hzero : a i = 0 := if_neg (show ¬ R i from hn)
    exact zero_ne_one (hzero.symm.trans (e i))
