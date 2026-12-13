import OMAStatements.S_mo_514319

open scoped Matrix.Norms.Operator

variable {L : Type*} [Field L]

private structure Good (p : L → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  zero : p 0 = 0
  one : p 1 = 1
  add : ∀ x y, p (x + y) ≤ p x + p y
  mul : ∀ x y, p (x * y) ≤ p x * p y
  neg : ∀ x, p (-x) = p x

private theorem kiInf_add {I : Type*} [Nonempty I] {a b : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {t : ℝ}
    (h : ∀ i j, t ≤ a i + b j) : t ≤ (⨅ i, a i) + ⨅ j, b j := by
  rw [ciInf_add (show BddBelow (Set.range a) from
    ⟨0, by rintro _ ⟨i, rfl⟩; exact ha i⟩)]
  refine le_ciInf fun i => ?_
  rw [add_ciInf (show BddBelow (Set.range b) from
    ⟨0, by rintro _ ⟨j, rfl⟩; exact hb j⟩)]
  exact le_ciInf (h i)

private theorem kiInf_mul {I : Type*} [Nonempty I] {a b : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {t : ℝ}
    (h : ∀ i j, t ≤ a i * b j) : t ≤ (⨅ i, a i) * ⨅ j, b j := by
  rw [Real.iInf_mul_of_nonneg (le_ciInf hb)]
  refine le_ciInf fun i => ?_
  rw [Real.mul_iInf_of_nonneg (ha i)]
  exact le_ciInf (h i)

private theorem minimal_good {a : L → ℝ} (ha : Good a) :
    ∃ p ≤ a, Good p ∧ ∀ q ≤ p, Good q → p ≤ q := by
  let S : Set (L → ℝ)ᵒᵈ := {p | Good (OrderDual.ofDual p)}
  suffices ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ b ∈ S, ∀ z ∈ c, z ≤ b by
    obtain ⟨p, hp, hg, hm⟩ := zorn_le_nonempty₀ S this (OrderDual.toDual a) ha
    exact ⟨OrderDual.ofDual p, hp, hg, fun q hq g => hm g hq⟩
  intro c hc chain y hy
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  let f (i : c) := OrderDual.ofDual i.val
  have g (i : c) : Good (f i) := hc i.property
  let b (x : L) := ⨅ i : c, f i x
  have lb (i : c) (x : L) : b x ≤ f i x := by
    apply ciInf_le
    exact ⟨0, by rintro _ ⟨j, rfl⟩; exact (g j).nn x⟩
  have both (i j : c) : ∃ k : c, f k ≤ f i ∧ f k ≤ f j := by
    rcases chain.total i.property j.property with e | e
    · exact ⟨j, e, le_rfl⟩
    · exact ⟨i, le_rfl, e⟩
  refine ⟨OrderDual.toDual b, ?_, fun z hz => lb ⟨z,hz⟩⟩
  change Good b
  refine ⟨fun x => le_ciInf fun i => (g i).nn x, ?_, ?_, ?_, ?_, ?_⟩
  · simp [b, fun i => (g i).zero]
  · simp [b, fun i => (g i).one]
  · intro x z
    refine kiInf_add (fun i => (g i).nn x) (fun i => (g i).nn z) fun i j => ?_
    obtain ⟨k, e, d⟩ := both i j
    exact (lb k _).trans (((g k).add x z).trans (add_le_add (e x) (d z)))
  · intro x z
    refine kiInf_mul (fun i => (g i).nn x) (fun i => (g i).nn z) fun i j => ?_
    obtain ⟨k, e, d⟩ := both i j
    exact (lb k _).trans (((g k).mul x z).trans
      (mul_le_mul (e x) (d z) ((g k).nn z) ((g i).nn x)))
  · intro x
    exact iInf_congr fun i => (g i).neg x

private theorem good_pos {p : L → ℝ} (g : Good p) {c : L} (hc : c ≠ 0) : 0 < p c := by
  apply lt_of_le_of_ne (g.nn c)
  intro e
  have h := g.mul c c⁻¹
  rw [mul_inv_cancel₀ hc, g.one, ← e, zero_mul] at h
  exact one_pos.not_ge h

/-- Give c the lower price t = sqrt(p(c²)). Products of two c terms
can be paid for exactly, so the infimum remains submultiplicative. -/
private theorem square_good {p : L → ℝ} (g : Good p)
    (hm : ∀ q ≤ p, Good q → p ≤ q) (c : L) : p (c ^ 2) = p c ^ 2 := by
  by_cases hc : c = 0
  · simp [hc, g.zero]
  let t := Real.sqrt (p (c ^ 2))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : t ^ 2 = p (c ^ 2) := Real.sq_sqrt (g.nn _)
  have ht' : t ≤ p c := by
    have e := g.mul c c
    rw [← sq] at e
    nlinarith [g.nn c]
  let cost (x z : L) := p (x - c * z) + t * p z
  let q (x : L) := ⨅ z, cost x z
  have nn (x z : L) : 0 ≤ cost x z :=
    add_nonneg (g.nn _) (mul_nonneg ht (g.nn _))
  have lb (x z : L) : q x ≤ cost x z :=
    ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact nn x i⟩ z
  have le (x : L) : q x ≤ p x := by simpa [cost, g.zero] using lb x 0
  have nq (x : L) : 0 ≤ q x := le_ciInf (nn x)
  have neg (x : L) : q (-x) ≤ q x := by
    refine le_ciInf fun z => (lb _ (-z)).trans ?_
    simp only [cost, mul_neg, ← neg_sub', g.neg]
    exact le_rfl
  have hq : Good q := by
    refine ⟨nq, le_antisymm ((le 0).trans_eq g.zero) (nq 0),
      le_antisymm ((le 1).trans_eq g.one) ?_, ?_, ?_, fun x =>
      le_antisymm (neg x) (by simpa using neg (-x))⟩
    · refine le_ciInf fun z => ?_
      apply le_of_mul_le_mul_left _ (good_pos g hc)
      rw [mul_one]
      calc
        p c = p (c * (1 - c * z) + c ^ 2 * z) := by ring_nf
        _ ≤ p (c * (1 - c * z)) + p (c ^ 2 * z) := g.add _ _
        _ ≤ p c * p (1 - c * z) + p (c ^ 2) * p z := add_le_add (g.mul _ _) (g.mul _ _)
        _ ≤ p c * cost 1 z := by
          unfold cost
          rw [← he, mul_add, ← mul_assoc (p c)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (by rw [sq]; exact mul_le_mul_of_nonneg_right ht' ht) (g.nn _))
    · intro x y
      refine kiInf_add (nn x) (nn y) fun i j => (lb _ (i+j)).trans ?_
      unfold cost
      rw [show x+y-c*(i+j) = (x-c*i)+(y-c*j) by ring]
      linarith [g.add (x-c*i) (y-c*j), mul_le_mul_of_nonneg_left (g.add i j) ht]
    · intro x y
      refine kiInf_mul (nn x) (nn y) fun i j => ?_
      let a := x - c * i
      let b := y - c * j
      refine (lb _ (a*j+b*i)).trans ?_
      change p (x*y-c*(a*j+b*i)) + t * p (a*j+b*i) ≤ (p a+t*p i)*(p b+t*p j)
      rw [show x*y-c*(a*j+b*i) = a*b+c^2*(i*j) by unfold a b; ring]
      have h := (g.mul (c^2) (i*j)).trans (mul_le_mul_of_nonneg_left (g.mul i j) (g.nn _))
      rw [← he] at h
      have h' := mul_le_mul_of_nonneg_left
        ((g.add (a*j) (b*i)).trans (add_le_add (g.mul a j) (g.mul b i))) ht
      linarith [g.add (a*b) (c^2*(i*j)), g.mul a b]
  have hc' : p c ≤ t := by
    have h := (hm q le hq c).trans (lb c 1)
    simpa [cost, g.one, g.zero] using h
  rw [← he, le_antisymm ht' hc']

private theorem make_abs {a : L → ℝ} (ha : Good a) :
    ∃ w : AbsoluteValue L ℝ, ∀ x, w x ≤ a x := by
  obtain ⟨p, hpa, g, hm⟩ := minimal_good ha
  let r : RingSeminorm L := {
    toFun := p
    map_zero' := g.zero
    add_le' := g.add
    neg' := g.neg
    mul_le' := g.mul }
  have hr : r 1 ≤ 1 := g.one.le
  have pm : IsPowMul r := by
    intro x n _
    refine le_antisymm (map_pow_le_pow' hr x n) ?_
    change p x ^ n ≤ p (x ^ n)
    by_cases hx : x = 0
    · subst x
      cases n <;> simp [g.zero, g.one]
    have hp (m : ℕ) : p (x ^ (2 ^ m)) = p x ^ (2 ^ m) := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_mul, square_good g hm, ih, ← pow_mul]
    let j := 2 ^ n - n
    have hj : n + j = 2 ^ n := Nat.add_sub_of_le Nat.lt_two_pow_self.le
    apply le_of_mul_le_mul_right _ (pow_pos (good_pos g hx) j)
    rw [← pow_add, hj, ← hp n, ← hj, pow_add]
    exact (g.mul _ _).trans (mul_le_mul_of_nonneg_left (map_pow_le_pow' hr x j) (g.nn _))
  have mul (x y : L) : p (x*y) = p x * p y := by
    by_cases hx : x = 0
    · simp [hx, g.zero]
    have hn : r x ≠ 0 := (good_pos g hx).ne'
    let s := seminormFromConst hr hn pm
    have hs : Good (fun z => s z) :=
      ⟨fun z => apply_nonneg s z, s.map_zero', seminormFromConst_one hr hn pm,
        s.add_le', s.mul_le', s.neg'⟩
    have le : (fun z => s z) ≤ p := seminormFromConst_le_seminorm hr hn pm
    have e : (fun z => s z) = p := le_antisymm le (hm _ le hs)
    rw [← e]
    exact seminormFromConst_const_mul hr hn pm y
  have eq (x : L) : p x = 0 ↔ x = 0 := by
    exact ⟨fun h => by_contra fun hx => (good_pos g hx).ne' h,
      fun h => h.symm ▸ g.zero⟩
  exact ⟨{toFun := p, map_mul' := mul, nonneg' := g.nn, eq_zero' := eq,
          add_le' := g.add}, hpa⟩

theorem OMA.solution : type_of% @OMA.S_mo_514319.main := by
  intro K L _ _ _ _ v
  let _ := v.toNormedField
  let b := Module.finBasis K L
  have : Nonempty (Fin (Module.finrank K L)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let M := Algebra.leftMulMatrix b
  have ha : Good (fun x => ‖M x‖) := by
    refine ⟨fun _ => norm_nonneg _, by simp, by simp, ?_, ?_, by simp⟩
    · intro x y
      rw [map_add]
      exact norm_add_le _ _
    · intro x y
      rw [map_mul]
      exact norm_mul_le _ _
  obtain ⟨w, hw⟩ := make_abs ha
  have h (a : K) : w (algebraMap K L a) ≤ v a := by
    have e := hw (algebraMap K L a)
    rw [M.commutes, norm_algebraMap, norm_one, mul_one] at e
    exact e
  refine ⟨w, fun a => le_antisymm (h a) ?_⟩
  by_cases he : a = 0
  · simp [he]
  apply le_of_mul_le_mul_right _ (v.pos (inv_ne_zero he))
  rw [← map_mul, mul_inv_cancel₀ he, map_one]
  have e := mul_le_mul_of_nonneg_left (h a⁻¹) (w.nonneg (algebraMap K L a))
  rwa [← map_mul, ← map_mul, mul_inv_cancel₀ he, map_one, map_one] at e
