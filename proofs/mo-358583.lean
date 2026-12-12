import OMAStatements.S_mo_358583

/- Following #208168, put r = p mod 24. Use a single finite check for
the units modulo 24. The same identity that gives the solution also
rules out p dividing 24, so minimality needs no factorization. -/
theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp h x
  have u (d : ℕ) (hd : 2 ≤ d) (he : d < 5) : ¬ d ∣ p := by
    intro e
    have := hp.eq_one_or_self_of_dvd d e
    omega
  have := u 2 (by decide) (by decide)
  have := u 3 (by decide) (by decide)
  have t : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val ^ 2 % 24 = 1 := by decide
  have s : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    exact t ⟨p % 24, by omega⟩ (by simp only; omega) (by simp only; omega)
  have a : p ^ 2 = 24 * (p * (p / 24)) + p * (p % 24) := by
    nlinarith [congrArg (p * ·) (Nat.div_add_mod p 24)]
  have b : p ≤ p * (p % 24) := Nat.le_mul_of_pos_right _ (by omega)
  have := Nat.mul_lt_mul_of_pos_left (show p % 24 < 24 by omega) hp.pos
  have e : 24 * x + 1 = p * (p % 24) := by omega
  have d : p ∣ 24 * x + 1 := ⟨_, e⟩
  refine ⟨by omega, by omega, d, ?_⟩
  intro y _ hy dy
  have k := Nat.dvd_sub d dy
  rw [show 24 * x + 1 - (24 * y + 1) = 24 * (x-y) by omega] at k
  rcases hp.dvd_mul.mp k with f | f
  · exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left f x)).mp d)
  · have := Nat.le_of_dvd (by omega) f
    omega
