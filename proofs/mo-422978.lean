import OMAStatements.S_mo_422978

open OMA.S_mo_422978

theorem OMA.solution : type_of% @OMA.S_mo_422978.main := by
  classical
  intro b
  have ord (z : ℂ) : analyticOrderNatAt completedRiemannZeta (1 - z) =
      analyticOrderNatAt completedRiemannZeta z := by
    let g : ℂ → ℂ := fun w => 1 - w
    have hg : AnalyticAt ℂ g z := analyticAt_const.sub analyticAt_id
    have hd : deriv g z ≠ 0 := by simp [g]
    have he : completedRiemannZeta ∘ g = completedRiemannZeta :=
      funext completedRiemannZeta_one_sub
    unfold analyticOrderNatAt
    change (analyticOrderAt completedRiemannZeta (g z)).toNat = _
    rw [← analyticOrderAt_comp_of_deriv_ne_zero hg hd, he]
  let flip : ZeroCopy b → ZeroCopy b := fun z =>
    ⟨(1 - z.val.1, z.val.2), by
      obtain ⟨h0, h1, hz, hm⟩ := z.property
      have hn : ∀ n : ℕ, z.val.1 ≠ -(n : ℂ) := by
        intro n h
        rw [h, Complex.neg_re, Complex.natCast_re] at h0
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have ho : z.val.1 ≠ 1 := by
        intro h
        rw [h, Complex.one_re] at h1
        exact lt_irrefl _ h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Complex.sub_re, Complex.one_re]
        linarith
      · simp only [Complex.sub_re, Complex.one_re]
        linarith
      · exact (riemannZeta_one_sub hn ho).trans (by rw [hz, mul_zero])
      · simp only [ord]
        exact hm⟩
  have hi : Function.Involutive flip := by
    intro z
    apply Subtype.ext
    exact Prod.ext (sub_sub_cancel 1 z.val.1) rfl
  let r : Equiv.Perm (ZeroCopy b) := ⟨flip, flip, hi, hi⟩
  have avg (g : ZeroCopy b → ℂ) (a : ℂ) (ha : HasSum g a) :
      HasSum (fun z => (g z + g (r z)) / 2) a := by
    have ht : HasSum (g ∘ r) a := r.hasSum_iff.mpr ha
    have h := (ha.add ht).div_const 2
    rw [show (a + a) / 2 = a by ring] at h
    exact h
  refine ⟨r, fun _ => rfl, avg, ?_⟩
  cases finite_or_infinite (ZeroCopy b) with
  | inl hf =>
    left
    let := Fintype.ofFinite (ZeroCopy b)
    have hc : HasSum (fun _ : ZeroCopy b => (1 : ℂ)) (Nat.card (ZeroCopy b) : ℂ) := by
      simpa [Nat.card_eq_fintype_card] using hasSum_fintype (fun _ : ZeroCopy b => (1 : ℂ))
    refine ⟨hf, hc, ?_⟩
    let g : ZeroCopy b → ℂ := fun z => z.val.1
    have he : (fun z => (g z + g (r z)) / 2) = fun _ => (1 : ℂ) / 2 := by
      funext z
      change (z.val.1 + (1 - z.val.1)) / 2 = _
      ring
    have h := avg g _ (hasSum_fintype g)
    rw [he] at h
    rw [← h.unique (hc.div_const 2)]
    exact hasSum_fintype g
  | inr hinf =>
    right
    let : DiscreteTopology riemannZetaZeros := isDiscrete_riemannZetaZeros.to_subtype
    have : Countable riemannZetaZeros := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    let j : ZeroCopy b → riemannZetaZeros × ℕ :=
      fun z => (⟨z.val.1, z.property.2.2.1⟩, z.val.2)
    have : Countable (ZeroCopy b) := Function.Injective.countable (f := j) (by
      intro x y h
      exact Subtype.ext (Prod.ext (congrArg (fun t => t.1.val) h) (congrArg Prod.snd h)))
    refine ⟨nonempty_equiv_of_countable, ?_⟩
    intro e
    have series (s : ℂ) (hs : 1 < s.re) :
        HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      apply Summable.hasSum
      have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
      simpa using h
    constructor
    · refine ⟨riemannZeta, analyticOn_riemannZeta, riemannZeta_zero, ?_⟩
      intro s hs
      simpa only [show ((1 : ℂ) + 1) / 2 = 1 by ring] using series s hs
    · refine ⟨fun s => riemannZeta s / 2, analyticOn_riemannZeta.div_const, ?_, ?_⟩
      · change riemannZeta 0 / 2 = _
        rw [riemannZeta_zero]
        ring
      intro s hs
      have he (n : ℕ) : (id (e n).val.1 + id (r (e n)).val.1) / 2 /
          ((n : ℂ) + 1) ^ s = 1 / ((n : ℂ) + 1) ^ s / 2 := by
        change ((e n).val.1 + (1 - (e n).val.1)) / 2 / _ = _
        ring
      simp_rw [he]
      exact (series s hs).div_const 2