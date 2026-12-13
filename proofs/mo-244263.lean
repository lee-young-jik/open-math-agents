import OMAStatements.S_mo_244263

open NumberField OMA.S_mo_244263

variable {n : ℕ} {K : Type} [Field K] [NumberField K]

private lemma pigeon (Q : ℕ) (a : Fin n → ℚ) (pos : 0 < Q) :
    ∃ j l : ℕ, l < j ∧ j ≤ Q^n ∧ cell Q a j = cell Q a l := by
  have hp : (0:ℚ) < Q := by exact_mod_cast pos
  have lower (j i) : 0 ≤ cell Q a j i :=
    Int.floor_nonneg.mpr (mul_nonneg hp.le (Int.fract_nonneg _))
  have upper (j i) : cell Q a j i < (Q:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    simpa using (mul_lt_mul_of_pos_left (Int.fract_lt_one ((j:ℚ)*a i)) hp)
  let f : Fin (Q^n+1) → Fin n → Fin Q := fun j i =>
    ⟨(cell Q a j.val i).toNat,by have := upper j.val i; omega⟩
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have same : cell Q a x.val = cell Q a y.val := by
    funext i
    have e : (cell Q a x.val i).toNat = (cell Q a y.val i).toNat :=
      congrArg Fin.val (congrFun eq i)
    have := lower x.val i
    have := lower y.val i
    omega
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨y,x,h,Nat.le_of_lt_succ y.isLt,same.symm⟩
  · exact ⟨x,y,h,Nat.le_of_lt_succ x.isLt,same⟩

private lemma project (b : Fin n → 𝓞 K) (a : Fin n → ℚ) (Q C q : ℕ) (m : Fin n → ℤ)
    (hp : 0 < Q) (hq : 0 < q) (bd : q ≤ C*Q^n)
    (small : ∀ i, (Q : ℚ) * |q * a i - (m i : ℚ)| ≤ C) :
    good b a Q C q m := by
  refine ⟨hq,bd,?_,?_,?_⟩
  · rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  · refine ⟨∑ i, (m i : 𝓞 K) * b i, ?_⟩
    have hq' : (q:K) ≠ 0 := by exact_mod_cast hq.ne'
    unfold combine
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_intCast,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    field_simp
  intro σ
  have coef (i) : ‖((a i - (m i:ℚ) / q : ℚ) : ℂ)‖ ≤ (C:ℝ)/(q*(Q:ℝ)) := by
    have hpr : (0:ℚ) < Q := by exact_mod_cast hp
    have hqr : (0:ℚ) < q := by exact_mod_cast hq
    have h : |a i - (m i:ℚ)/q| ≤ (C:ℚ)/(q*(Q:ℚ)) := by
      rw [← mul_div_cancel_left₀ (a i) hqr.ne', ← sub_div, abs_div,
        abs_of_pos hqr,div_le_div_iff₀ hqr (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (small i) hqr.le]
    rw [Complex.norm_ratCast, ← Rat.cast_abs]
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast] at hr
    exact hr
  unfold combine
  rw [← Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul, ← Rat.cast_sub, map_mul, map_ratCast, norm_mul]
  exact mul_le_mul_of_nonneg_right (coef i) (norm_nonneg _)

private lemma collide (a : Fin n → ℚ) (Q j l : ℕ) (lt : l < j)
    (eq : cell Q a j = cell Q a l) (i : Fin n) :
    (Q:ℚ) * |((j-l:ℕ):ℚ) * a i - (diff a j l i : ℚ)| ≤ 1 := by
  let x := (Q:ℚ)*Int.fract ((j:ℚ)*a i)
  let y := (Q:ℚ)*Int.fract ((l:ℚ)*a i)
  have e : ⌊x⌋ = ⌊y⌋ := congrFun eq i
  have h : |x-y| ≤ 1 := by
    have u := Int.floor_le x
    have v := Int.lt_floor_add_one x
    rw [e] at u v
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one y],by linarith [Int.floor_le y]⟩
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) Q), ← abs_mul]
  apply le_trans _ h
  apply le_of_eq
  congr 1
  unfold x y Int.fract diff
  rw [Nat.cast_sub lt.le,Int.cast_sub]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_244263.main := by
  intro K _ _ n b a Q hp
  refine ⟨pigeon Q a hp, ?_, ?_⟩
  · intro j l lt hj eq
    exact project b a Q 1 (j-l) _ hp (by omega) (by simpa using (Nat.sub_le j l).trans hj)
      (by simpa using collide a Q j l lt eq)
  · intro C q m hC hs
    obtain ⟨nz,bd,h⟩ := hs
    have hpr : (0:ℚ) < Q := by exact_mod_cast hp
    have small (i) : (Q:ℚ)*|q*a i - (m i:ℚ)| ≤ C := by
      have e := h i
      rw [pow_succ,mul_assoc,mul_comm (C:ℚ)] at e
      exact le_of_mul_le_mul_left e (by positivity)
    apply project b a Q C q m hp _ bd small
    by_contra! zero
    have z : q = 0 := by omega
    obtain ⟨i,hi⟩ := nz.resolve_left (not_not.mpr z)
    have big : (1:ℚ) ≤ |(m i:ℚ)| := by
      have : 1 ≤ |m i| := by
        rcases le_total 0 (m i) with u|u
        · rw [abs_of_nonneg u]; omega
        · rw [abs_of_nonpos u]; omega
      exact_mod_cast this
    have e := small i
    rw [z,Nat.cast_zero,zero_mul,zero_sub,abs_neg] at e
    have cl : (C:ℚ) < Q := by exact_mod_cast hC
    nlinarith
