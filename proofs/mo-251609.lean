import OMAStatements.S_mo_251609

open OMA.S_mo_251609 Filter Topology

private theorem wpos (t : ℝ) (i : ℤ) : 0 < weight t i := Real.exp_pos _

private theorem wle {t : ℝ} (ht : 0 < t) (i : ℤ) : weight t i ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem wlim (i : ℤ) : Tendsto (fun t => weight t i) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun t => weight t i) := by unfold weight; fun_prop
  simpa [weight] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

private noncomputable def major (i : ℤ) : ℝ :=
  1 / (i : ℝ)^2 + if i = 0 then 1 else 0

private theorem major_sum : Summable major :=
  (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable

private theorem major_bound {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (i : ℤ) :
    ‖t * weight t i‖ ≤ major i := by
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht (wpos t i))]
  by_cases h : i = 0
  · simpa [major, h, weight] using hu
  have hi : (i : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [weight, major, if_neg h, add_zero, Real.exp_neg, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_ne_zero hi)]
  linarith [Real.add_one_le_exp (t * (i : ℝ)^2)]

private theorem ws {t : ℝ} (ht : 0 < t) : Summable (weight t) := by
  let r := min t 1
  have hr : 0 < r := lt_min ht one_pos
  have h : Summable (fun i => r * weight r i) :=
    Summable.of_norm_bounded major_sum (major_bound hr (min_le_right _ _))
  refine Summable.of_norm_bounded (h.mul_left r⁻¹) fun i => ?_
  rw [Real.norm_eq_abs, abs_of_pos (wpos _ _), inv_mul_cancel_left₀ hr.ne']
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (sq_nonneg _)))

private theorem small : Tendsto (fun t => t * mass t) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun t i => t * weight t i) (g := fun _ => 0) major_sum
    (𝓕 := 𝓝[>] 0) (fun i => by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (α := ℝ) (x := 𝓝 0))).mul (wlim i))
    (by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht hu
      exact major_bound ht (le_of_lt hu))
  simpa [mass, tsum_mul_left] using h

private theorem large : Tendsto mass (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt b
  let A := Finset.Ico (0 : ℤ) n
  have h : Tendsto (fun t => ∑ i ∈ A, weight t i) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    simpa [A] using tendsto_finsetSum (f := fun i t => weight t i) (a := fun _ => 1)
      A (fun i _ => wlim i)
  filter_upwards [h.eventually (lt_mem_nhds hn), self_mem_nhdsWithin] with t he ht
  exact (le_of_lt he).trans ((ws ht).sum_le_tsum A (fun i _ => (wpos t i).le))

private theorem es {a : ℤ → ℝ} (ha : bounded a) {t : ℝ} (ht : 0 < t) :
    Summable (fun i => weight t i * a i) := by
  obtain ⟨B, _, h⟩ := ha
  apply Summable.of_norm_bounded ((ws ht).mul_right B)
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wpos _ _)]
  exact mul_le_mul_of_nonneg_left (h i) (wpos _ _).le

private theorem shifted {a : ℤ → ℝ} (ha : bounded a) {t : ℝ} (ht : 0 < t) :
    energy (lap a) t = ∑' i, lap (weight t) i * a i := by
  have hb (k : ℤ) : bounded (fun i => a (i+k)) := by
    obtain ⟨B,hB,h⟩ := ha
    exact ⟨B,hB,fun i => h _⟩
  have hz (k : ℤ) : Summable (fun i => weight t (i-k) * a i) := by
    simpa [Function.comp_def] using
      (es (hb k) ht).comp_injective (Equiv.subRight k).injective
  have eq (k : ℤ) : (∑' i, weight t (i-k) * a i) = ∑' i, weight t i * a (i+k) := by
    simpa using (Equiv.subRight k).tsum_eq (fun i => weight t i * a (i+k))
  have hp := hz (-1)
  have hm := es (hb (-1)) ht
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hp hm
  have hm' : Summable (fun i => weight t i * a (i-1)) := hm
  have hp' : Summable (fun i => weight t (i+1) * a i) := hp
  have et : (∑' i, weight t (i+1) * a i) = ∑' i, weight t i * a (i-1) := by
    simpa [sub_eq_add_neg] using eq (-1)
  simp only [energy, lap, mul_sub, mul_add, add_mul, sub_mul,
    mul_left_comm (weight t _) 2]
  simp only [mul_assoc]
  rw [((es (hb 1) ht).add hm').tsum_sub ((es ha ht).mul_left 2),
      (hp'.add (hz 1)).tsum_sub ((es ha ht).mul_left 2),
      (es (hb 1) ht).tsum_add hm', hp'.tsum_add (hz 1), eq 1, et, add_comm]

private theorem curvature {t : ℝ} (ht : 0 < t) (i : ℤ) :
    |lap (weight t) i| ≤ lap (weight t) i + 4*t * weight t i := by
  have est (j : ℤ) : (-(t*(j : ℝ)^2) + t*(i : ℝ)^2 + 1) * weight t i ≤ weight t j := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (wpos t i).le).trans
    unfold weight
    rw [← Real.exp_add, add_neg_cancel_right]
  have a := est (i+1)
  have b := est (i-1)
  push_cast at a b
  unfold lap
  exact abs_le.mpr ⟨by linarith, by linarith [mul_pos ht (wpos t i)]⟩

private theorem vanish {a : ℤ → ℝ} (ha : bounded a) :
    Tendsto (energy (lap a)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,b⟩ := ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun t => 4*B*(t * mass t)) (𝓝[>] 0) (𝓝 0) by
      simpa using small.const_mul (4*B))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have s := ws ht'
  have l : Summable (fun i => weight t (i+1)) := s.comp_injective (Equiv.addRight 1).injective
  have r : Summable (fun i => weight t (i-1)) := s.comp_injective (Equiv.subRight 1).injective
  have d : Summable (lap (weight t)) := (l.add r).sub (s.mul_left 2)
  have sum : (∑' i, lap (weight t) i) = 0 := by
    unfold lap
    rw [(l.add r).tsum_sub (s.mul_left 2), l.tsum_add r, s.tsum_mul_left,
      show (∑' i, weight t (i+1)) = mass t from (Equiv.addRight 1).tsum_eq _,
      show (∑' i, weight t (i-1)) = mass t from (Equiv.subRight 1).tsum_eq _]
    unfold mass
    ring
  have majorize := (d.add (s.mul_left (4*t))).mul_right B
  have bound (i : ℤ) : ‖lap (weight t) i * a i‖ ≤ (lap (weight t) i + 4*t * weight t i) * B := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (curvature ht' i) (b i) (abs_nonneg _) ((abs_nonneg _).trans (curvature ht' i))
  have ok := Summable.of_norm_bounded majorize bound
  rw [shifted ⟨B,hB,b⟩ ht']
  apply (norm_tsum_le_tsum_norm ok.norm).trans
  apply (ok.norm.tsum_le_tsum bound majorize).trans
  rw [tsum_mul_right, d.tsum_add (s.mul_left _), sum, tsum_mul_left]
  unfold mass
  exact le_of_eq (by ring)

private theorem expansion :
    ∀ (S : Type) (J : S → S → ℝ) (x y : ℤ → S) (c : ℝ) (u r : ℤ → ℝ),
      bounded (bond J x) → bounded (bond J y) → bounded u → Summable r →
      (∀ i, bond J x i - bond J y i = c + lap u i + r i) →
      Tendsto (fun t => energy (bond J x) t - energy (bond J y) t - mass t * c)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑' i, r i)) ∧
      ∀ L : ℝ, Tendsto (fun t => energy (bond J x) t - energy (bond J y) t)
        (𝓝[>] (0 : ℝ)) (𝓝 L) ↔ c = 0 ∧ L = ∑' i, r i := by
  intro S J x y c u r hx hy hu hr diff
  have br {t : ℝ} (ht : 0 < t) (i : ℤ) : ‖weight t i * r i‖ ≤ ‖r i‖ := by
    rw [norm_mul, Real.norm_of_nonneg (wpos _ _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (wle ht i)
  have dr : Tendsto (energy r) (𝓝[>] 0) (𝓝 (∑' i, r i)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun t i => weight t i * r i)
      hr.norm (fun i => ?_) ?_
    · simpa using (wlim i).mul_const (r i)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact br ht
  have bu : bounded (lap u) := by
    obtain ⟨B, hB, h⟩ := hu
    refine ⟨4*B, by positivity, fun i => ?_⟩
    unfold lap
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (h i)).2, (abs_le.mp (h (i+1))).1,
      (abs_le.mp (h (i-1))).1], by linarith [(abs_le.mp (h i)).1, (abs_le.mp (h (i+1))).2,
      (abs_le.mp (h (i-1))).2]⟩
  have lim : Tendsto (fun t => energy (bond J x) t - energy (bond J y) t - mass t * c)
      (𝓝[>] 0) (𝓝 (∑' i, r i)) := by
    have h := (vanish hu).add dr
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := ht
    have sr := Summable.of_norm_bounded hr.norm (br htp)
    unfold energy mass
    rw [← (es hx htp).tsum_sub (es hy htp), ← tsum_mul_right,
        ← ((es hx htp).sub (es hy htp)).tsum_sub ((ws htp).mul_right c),
        ← (es bu htp).tsum_add sr]
    apply tsum_congr
    intro i
    rw [← mul_sub, diff]
    ring
  refine ⟨lim, fun L => ?_⟩
  constructor
  · intro h
    have hc : c = 0 := by
      by_contra hn
      have m := (h.sub lim).div_const c
      simp only [sub_sub_cancel, mul_div_cancel_right₀ _ hn] at m
      obtain ⟨t, h1, h2⟩ := ((m.eventually (gt_mem_nhds (lt_add_one _))).and
        (large.eventually (eventually_ge_atTop ((L - ∑' i, r i)/c+1)))).exists
      exact (not_lt_of_ge h2) h1
    refine ⟨hc, tendsto_nhds_unique h ?_⟩
    simpa [hc] using lim
  · rintro ⟨rfl,rfl⟩
    simpa using lim

private theorem diverges {a : ℤ → ℝ} (h : bounded a) (ha : ∀ i, 1 ≤ a i) :
    Tendsto (energy a) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ large
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (ws ht).tsum_le_tsum (fun i => le_mul_of_one_le_right (wpos t i).le (ha i)) (es h ht)

theorem OMA.solution : type_of% @OMA.S_mo_251609.main := by
  refine ⟨large, fun _ h _ ht => es h ht, ?_, expansion⟩
  have bx : bounded sample := by
    refine ⟨4, by norm_num, fun i => ?_⟩
    unfold sample stripe
    split_ifs <;> norm_num
  have by' : bounded (fun _ => 2) := ⟨2, by norm_num, by intro; norm_num⟩
  refine ⟨diverges bx ?_, diverges by' (by intro; norm_num), ?_⟩
  · intro i
    unfold sample stripe
    split_ifs <;> norm_num
  let u (i : ℤ) := -stripe i / 4
  have bu : bounded u := by
    refine ⟨1, by norm_num, fun i => ?_⟩
    unfold u stripe
    split <;> norm_num
  have r := hasSum_ite_eq (0 : ℤ) (1 : ℝ)
  apply ((expansion ℝ (fun a _ => a) sample (fun _ => 2) 0 u _
    bx by' bu r.summable ?_).2 1).mpr ⟨rfl, r.tsum_eq.symm⟩
  intro i
  simp only [bond, sample, lap, u, stripe]
  split_ifs <;> first | omega | norm_num
