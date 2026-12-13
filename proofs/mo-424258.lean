import OMAStatements.S_mo_424258

open OMA.S_mo_424258

private theorem coded {z : ℕ → Code} {f : Oracle} (hz : Computable z) (hf : Computable f)
    {m : ℕ → ℕ} (hm : Computable m) :
    Computable (fun p : ℕ × ℕ => table z f (m p.1) p.2) := by
  have hn := hm.comp (Computable.fst (β := ℕ))
  let g (p : ℕ × ℕ) (r : ℕ × Code) := update (m p.1) r.2 (f (m p.1,r))
  have hg : Computable₂ g := by
    apply Computable₂.mk
    have n := hn.comp (Computable.fst (β := ℕ × Code))
    have w := hf.comp (n.pair Computable.snd)
    have x := Computable.snd.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ × Code))
    have d := Primrec.nat_mul.to_comp.comp (Computable.succ.comp n)
      (Computable.succ.comp (Computable.snd.comp (Computable.snd.comp w)))
    have b := Computable.succ.comp (Computable.snd.comp (Computable.snd.comp x))
    exact (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp x) d)
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp w) b)).pair
      ((Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp x)) d)
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp w)) b)).pair
        (Primrec.nat_sub.to_comp.comp (Primrec.nat_mul.to_comp.comp b d) (Computable.const 1)))
  apply (Computable.snd.nat_rec (hz.comp hn) hg).of_eq
  rintro ⟨k,i⟩
  change Nat.rec (z (m k)) (fun j x => update (m k) x (f (m k,j,x))) i = table z f (m k) i
  induction i with
  | zero => rfl
  | succ i ih => simp only [ih, table]

private theorem decode_step (n : ℕ) (x f : Code) :
    value (update n x f) = value x + (1 / (n + 1 : ℝ)) * value f := by
  simp only [update, value]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))]
  push_cast
  field_simp
  ring

private theorem increment {F : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hc : ContinuousOn y (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt y (F t (y t)) t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, y b - y a = F t (y t) * (b-a) := by
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope y (fun t => F t (y t)) hab
    (hc.mono (Set.Icc_subset_Icc ha hb))
    (fun t h => hd t ⟨ha.trans_lt h.1, h.2.trans_le hb⟩)
  exact ⟨t, ht, ((eq_div_iff (sub_pos.mpr hab).ne').mp e).symm⟩

private theorem growth (L : ℕ) {h : ℝ} (hh : 0 < h) (i : ℕ) (hi : (i : ℝ)*h ≤ 1) :
    (1 + (L : ℝ)*h)^i ≤ (3 : ℝ)^L := by
  calc
    _ ≤ Real.exp (L*h) ^ i := by
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ Real.exp 1 ^ L := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) L)]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

private theorem accumulate (L : ℕ) {h C : ℝ} (hh : 0 < h) (hc : 0 ≤ C)
    (e : ℕ → ℝ) (e0 : e 0 ≤ h) (n : ℕ)
    (step : ∀ i < n, e (i+1) ≤ (1 + L*h)*e i + C*h^2)
    (hn : (n : ℝ)*h ≤ 1) : e n ≤ (C+1) * 3^L * h := by
  let r := 1 + (L : ℝ)*h
  have hr : 1 ≤ r := by unfold r; simp; positivity
  have bound (i : ℕ) (hi : i ≤ n) : e i ≤ (1 + i*h*C) * r^i * h := by
    induction i with
    | zero => simpa using e0
    | succ i ih =>
      apply (step i hi).trans
      calc
        _ ≤ r * ((1 + i*h*C) * r^i * h) + C*h^2 :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ r)) le_rfl
        _ ≤ (1 + ↑(i+1)*h*C) * r^(i+1) * h := by
          push_cast
          have s := mul_le_mul_of_nonneg_left (one_le_pow₀ hr (n := i+1))
            (show 0 ≤ C*h^2 by positivity)
          rw [pow_succ r i] at s ⊢
          linarith
  apply (bound n le_rfl).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (by nlinarith [mul_le_mul_of_nonneg_right hn hc]) (growth L hh n hn)
    (pow_nonneg (by linarith : 0 ≤ r) _) (by positivity)) hh.le

theorem OMA.solution : type_of% @OMA.S_mo_424258.main := by
  intro L B z f hz hf
  have hm : Computable (mesh L B) :=
    Primrec.nat_mul.to_comp.comp (Computable.const _) Computable.succ
  refine ⟨hm, coded hz hf hm, ?_⟩
  intro F y hc hd hb hl h0 hq k i hi
  let n := mesh L B k
  let h : ℝ := 1 / (n+1 : ℝ)
  let C : ℝ := L * ((B : ℝ) + 1) + 1
  have hh : 0 < h := by unfold h; positivity
  have clock (j : ℕ) : tick n j = j*h := by simp [tick,h,div_eq_mul_inv]
  have endpt (j : ℕ) (hj : j ≤ n+1) : (j : ℝ)*h ≤ 1 := by
    rw [← clock]
    unfold tick
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj)
  let E (j : ℕ) := |y (tick n j) - value (table z f n j)|
  have start : E 0 ≤ h := by simpa [E,table,tick,h] using h0 n
  have step (j : ℕ) (hj : j < i) : E (j+1) ≤ (1 + L*h)*E j + C*h^2 := by
    have jn : j ≤ n := by change i ≤ n+1 at hi; omega
    let a := tick n j
    let b := tick n (j+1)
    let x := table z f n j
    have ha : 0 ≤ a := by unfold a tick; positivity
    have h1 : b ≤ 1 := (clock _).trans_le (endpt _ (by omega))
    have d : b - a = h := by unfold b a; rw [clock,clock]; push_cast; ring
    have ab : a < b := by linarith
    obtain ⟨t, ht, et⟩ := increment hc hd ha h1 ab
    obtain ⟨u, hu, eu⟩ := increment hc hd ha (ht.2.le.trans h1) ht.1
    have t0 := ha.trans_lt ht.1
    have t1 := ht.2.trans_le h1
    have yt : |y t - y a| ≤ B*h := by
      rw [eu, abs_mul, abs_of_pos (sub_pos.mpr ht.1)]
      exact mul_le_mul (hb u ⟨ha.trans_lt hu.1, hu.2.trans t1⟩)
        (by linarith [ht.2]) (sub_pos.mpr ht.1).le (by positivity)
    have lip := hl t ⟨t0.le,t1.le⟩ a ⟨ha,ab.le.trans h1⟩ (y t) (value x)
    rw [abs_of_pos (sub_pos.mpr ht.1)] at lip
    have delta : |F t (y t) - value (f (n,j,x))| ≤ L*E j + C*h := by
      apply (abs_sub_le _ (F a (value x)) _).trans
      have tr : |y t - value x| ≤ B*h + E j :=
        (abs_sub_le _ (y a) _).trans (add_le_add yt le_rfl)
      have le := mul_le_mul_of_nonneg_left (add_le_add (show t-a ≤ h by linarith [ht.2]) tr)
        (Nat.cast_nonneg (α := ℝ) L)
      have dataErr : |F a (value x) - value (f (n,j,x))| ≤ h := hq n j jn x
      unfold C
      linarith
    rw [d] at et
    unfold E
    rw [table, decode_step]
    change |y b - (value x + h * value (f (n,j,x)))| ≤ (1+L*h)*E j + C*h^2
    rw [show y b - (value x + h * value (f (n,j,x))) =
      (y a - value x) + (F t (y t) - value (f (n,j,x)))*h by linarith]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hh]
    change E j + _ ≤ _
    linarith [mul_le_mul_of_nonneg_right delta hh.le]
  apply (accumulate L hh (by unfold C; positivity : 0 ≤ C) E start i step (endpt i hi)).trans
  unfold h
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold C n mesh
  push_cast
  linarith
