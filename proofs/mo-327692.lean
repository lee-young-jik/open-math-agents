import OMAStatements.S_mo_327692

/- Split three times the identity indicator into the constant and
mean-zero parts on rotations. Prepending two letters acts on these
parts by 4 and 1 respectively. -/
open OMA.S_mo_327692 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_327692.main := by
  let T (f : DihedralGroup 3 → ℚ) := fun g => f (gen 0 * g) + f (gen 1 * g)
  let G (f : DihedralGroup 3 → ℚ) := PowerSeries.mk fun n =>
    ∑ w : Fin n → Fin 2, f (List.ofFn fun i => gen (w i)).prod
  have step (f) : G f = C (f 1) + X * G (T f) := by
    ext n
    cases n with
    | zero => simp [G]
    | succ n =>
      rw [map_add, coeff_C, if_neg (Nat.succ_ne_zero _), zero_add, coeff_succ_X_mul]
      unfold G
      rw [coeff_mk, coeff_mk, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)),
        Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [T, List.ofFn_succ, Finset.sum_add_distrib]
  have mode (f) (c : ℚ) (h : T (T f) = fun g => c * f g) (z : T f 1 = 0) :
      G f = C (f 1) * (1 - C c * X ^ 2)⁻¹ := by
    have m : G (T (T f)) = C c * G f := by
      ext n
      simp [h, G, coeff_C_mul, Finset.mul_sum]
    have e : G f * (1 - C c * X ^ 2) = C (f 1) := by
      have a := step f
      rw [step (T f), z, map_zero, zero_add, m] at a
      rw [mul_sub, mul_one, sub_eq_iff_eq_add]
      exact a.trans (by ring)
    rw [← e, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  let r : DihedralGroup 3 → ℚ := fun g => match g with
    | .r _ => 1
    | .sr _ => 0
  let d := fun g => (if g = (1 : DihedralGroup 3) then (3 : ℚ) else 0) - r g
  have a := mode r 4 (by funext g; cases g <;> rename_i i <;> fin_cases i <;> decide +kernel) (by decide +kernel)
  have b := mode d 1 (by funext g; cases g <;> rename_i i <;> fin_cases i <;> decide +kernel) (by decide +kernel)
  have eq : G d + G r = C (3 : ℚ) * (PowerSeries.mk fun n =>
      ((Finset.univ.filter fun w : Fin n → Fin 2 =>
        (List.ofFn fun i => gen (w i)).prod = 1).card : ℚ)) := by
    ext n
    simp [G, d, coeff_C_mul, ← Finset.sum_filter, mul_comm]
  rw [a, b, show r 1 = 1 by decide +kernel, show d 1 = 2 by decide +kernel, map_one,
    map_ofNat, map_ofNat] at eq
  rw [one_mul, one_mul] at eq
  rw [eq, ← mul_assoc, ← map_mul, show (1 / 3 : ℚ) * 3 = 1 by norm_num, map_one, one_mul]
