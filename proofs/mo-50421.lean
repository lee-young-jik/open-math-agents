import OMAStatements.S_mo_50421

open OMA.S_mo_50421 Filter Topology ContDiff FormalMultilinearSeries

private noncomputable def jet {d : ℕ} (V : State d → State d) (H : State d → ℝ) :
    ℕ → State d → ℝ
  | 0 => H
  | n + 1 => fun x => fderiv ℝ (jet V H n) x (V x)

private theorem smooth_jet {d : ℕ} {V : State d → State d} {H : State d → ℝ}
    (hv : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ H) (n : ℕ) :
    ContDiff ℝ ∞ (jet V H n) := by
  induction n with
  | zero => exact hh
  | succ n ih => exact (ih.fderiv_right (by simp)).clm_apply hv

private theorem along {d : ℕ} {V : State d → State d} {H : State d → ℝ}
    (hv : ContDiff ℝ ∞ V) (hh : ContDiff ℝ ∞ H) {x : ℝ → State d}
    (hx : ∀ᶠ t in 𝓝 0, HasDerivAt x (V (x t)) t) (n : ℕ) :
    iteratedDeriv n (H ∘ x) =ᶠ[𝓝 0] (jet V H n) ∘ x := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    filter_upwards [hx] with t ht
    exact (((smooth_jet hv hh n).differentiable (by simp) (x t)).hasFDerivAt.comp_hasDerivAt t ht).deriv

private theorem interpolate (a : ℕ → ℝ) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ ∀ n, iteratedDeriv n f 0 / n.factorial = a n := by
  let p := ofScalars ℝ a
  have hr : (↑(1 : NNReal) : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound 1
    intro n
    simpa [p, ofScalars_norm] using ha n
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)
  refine ⟨p.sum, hp.analyticAt, ?_⟩
  have eq := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  exact congrFun ((ofScalars_series_eq_iff ℝ _ a).mp eq)

theorem OMA.solution : type_of% @OMA.S_mo_50421.main := by
  constructor
  · intro f hf
    refine ⟨deriv f, hf.deriv, ?_, ?_⟩
    · filter_upwards [hf.eventually_analyticAt] with t ht
      exact ht.differentiableAt.hasDerivAt
    · intro g hg h0 he
      have h : deriv g =ᶠ[𝓝 0] deriv f := he.mono fun _ ht => ht.deriv
      have eq : ∀ n, iteratedDeriv n g 0 = iteratedDeriv n f 0 := by
        intro n
        cases n with
        | zero => simpa using h0
        | succ n => rw [iteratedDeriv_succ', iteratedDeriv_succ', h.iteratedDeriv_eq n]
      filter_upwards [hg.hasFPowerSeriesAt.eventually_hasSum,
        hf.hasFPowerSeriesAt.eventually_hasSum] with t ht hu
      simp only [zero_add, eq] at ht hu
      exact ht.unique hu
  · intro d V H hv hh
    let J (i : ℕ) (x : State (d i)) (j : Fin (d i + 1)) : ℝ :=
      jet (V i) (H i) (Nat.pair i j.val) x / (Nat.pair i j.val).factorial
    have miss (i : ℕ) : ∃ y ∈ (Set.range (J i))ᶜ, ‖y‖ < 1 := by
      have hJ : ContDiff ℝ 1 (J i) := by
        apply contDiff_pi.mpr
        intro j
        exact ((smooth_jet (hv i) (hh i) (Nat.pair i j.val)).of_le (by simp)).div_const _
      have hd := hJ.dense_compl_range_of_finrank_lt_finrank
        (by simp [State])
      simpa using hd.exists_dist_lt 0 (by norm_num : (0 : ℝ) < 1)
    choose y hy hb using miss
    let block (i j : ℕ) : ℝ := if h : j < d i + 1 then y i ⟨j, h⟩ else 0
    let a (n : ℕ) := block n.unpair.1 n.unpair.2
    have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
      unfold a block
      split
      · exact (norm_le_pi_norm _ _).trans (hb _).le
      · simp
    obtain ⟨f, hf, ht⟩ := interpolate a ha
    refine ⟨f, hf, ?_⟩
    rintro i ⟨x, hx, he⟩
    apply hy i
    refine ⟨x 0, ?_⟩
    funext j
    have h := ht (Nat.pair i j.val)
    rw [he.iteratedDeriv_eq, (along (hv i) (hh i) hx _).eq_of_nhds] at h
    unfold a at h
    rw [Nat.unpair_pair] at h
    simpa only [J, block, dif_pos j.isLt, Function.comp_apply, Fin.eta] using h
