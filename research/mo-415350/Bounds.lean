import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic

namespace CubicSearch

theorem bounds (x y k : ℕ) (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hlt : k < x) (he : x^3 + 1 = (x-k)*y^3) :
    ∃ a b : ℕ, y = a*b ∧ a^3 ∣ 3*(x+1) ∧ b^3 ∣ x^2-x+1 ∧
      x^2 < y^3 ∧ x < 3*b^3+2 := by
  let t := x+1
  let f := x^2-x+1
  let a := y.gcd t
  let b := y/a
  let c := t/a
  have ht : 0 < t := Nat.succ_pos _
  have ha : 0 < a := Nat.gcd_pos_of_pos_left t hy
  have ay : a ∣ y := Nat.gcd_dvd_left _ _
  have at' : a ∣ t := Nat.gcd_dvd_right _ _
  have yab : y = a*b := (Nat.mul_div_cancel' ay).symm
  have tac : t = a*c := (Nat.mul_div_cancel' at').symm
  have bc : b.Coprime c := Nat.coprime_div_gcd_div_gcd ha
  have xf : f+x = x^2+1 := by
    dsimp [f]
    have : x ≤ x^2 := by nlinarith
    omega
  have tf : t*f = x^3+1 := by
    dsimp [t]
    nlinarith [congrArg (fun z : ℕ => x*z) xf]
  have dvd : y^3 ∣ t*f := ⟨x-k, by rw [tf, he, mul_comm]⟩
  have bf : b^3 ∣ f := by
    apply (bc.pow_left 3).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left ha
    rw [← mul_assoc, ← tac]
    refine dvd_trans ?_ dvd
    rw [yab,mul_pow]
    exact mul_dvd_mul (dvd_pow_self _ (by decide : 3 ≠ 0)) dvd_rfl
  have af : a^3 ∣ 3*t := by
    have h₁ : a^3 ∣ t*t^2 := by
      rw [show t*t^2 = t^3 by ring]
      exact pow_dvd_pow_of_dvd at' 3
    have h₂ : a^3 ∣ t*f := dvd_trans (pow_dvd_pow_of_dvd ay 3) dvd
    have hd := Nat.dvd_sub h₁ h₂
    have eq : t*t^2 - t*f = 3*t*x := by
      have h : t^2 = f + 3*x := by dsimp [t]; nlinarith
      rw [h, mul_add, Nat.add_sub_cancel_left]
      ring
    rw [eq] at hd
    have cp : t.Coprime x := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).symm
    exact ((cp.of_dvd_left at').pow_left 3).dvd_of_dvd_mul_right hd
  have xx : x^2 < y^3 := by
    apply (Nat.mul_lt_mul_left hx).mp
    nlinarith [Nat.mul_le_mul_right (y^3) (show x-k ≤ x by omega)]
  refine ⟨a,b,yab,af,bf,xx,?_⟩
  have ub : y^3 ≤ 3*t*b^3 := by
    rw [yab,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega) af)
  by_contra! h
  dsimp [t] at ub
  nlinarith [Nat.mul_le_mul_right (x+1) h]

#print axioms bounds
end CubicSearch

namespace CubicSearch

theorem exact_test (x y : ℕ) (hx : 1 < x) (hy : 0 < y) :
    (∃ k : ℕ, 0 < k ∧ k < x ∧ x^3+1 = (x-k)*y^3) ↔
    ∃ a b : ℕ, y = a*b ∧ a^3 ∣ 3*(x+1) ∧ b^3 ∣ x^2-x+1 ∧
      x^2 < y^3 ∧ x < 3*b^3+2 := by
  constructor
  · rintro ⟨k,hk,hl,he⟩
    exact bounds x y k (by omega) hy hk hl he
  rintro ⟨a,b,h,⟨u,hu⟩,⟨v,hv⟩,hxy,_⟩
  have xf : x^2-x+1+x = x^2+1 := by
    have : x ≤ x^2 := by nlinarith
    omega
  have tf : (x+1)*(x^2-x+1) = x^3+1 := by
    nlinarith [congrArg (fun z : ℕ => x*z) xf]
  have huv : 3 ∣ u*v := by
    have hu3 : 3 ∣ a^3*u := ⟨x+1, hu.symm⟩
    rcases Nat.prime_three.dvd_mul.mp hu3 with ha | h3
    · obtain ⟨j,hj⟩ := Nat.prime_three.dvd_of_dvd_pow ha
      have ht : x+1 = 9*(j^3*u) := by
        rw [hj] at hu
        linarith
      have hf : x^2-x+1 + 3*x = (x+1)^2 := by nlinarith
      have hf3 : 3 ∣ b^3*v := by
        rw [← hv]
        have ht3 : 3 ∣ x+1 := by omega
        exact (Nat.dvd_add_iff_left (dvd_mul_right 3 x)).mpr
          (hf.symm ▸ (dvd_pow ht3 (by decide : 2 ≠ 0)))
      rcases Nat.prime_three.dvd_mul.mp hf3 with hb | hv3
      · obtain ⟨i,hi⟩ := Nat.prime_three.dvd_of_dvd_pow hb
        rw [hi] at hv
        have h9 : 9 ∣ x^2-x+1 := ⟨3*i^3*v, by rw [hv]; ring⟩
        have ht9 : 9 ∣ (x+1)^2 := dvd_pow (show 9 ∣ x+1 by omega) (by decide)
        omega
      · exact dvd_mul_of_dvd_right hv3 _
    · exact dvd_mul_of_dvd_left h3 _
  obtain ⟨d,hd⟩ := huv
  have eq : x^3+1 = d*y^3 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*(x^3+1) = 3*(x+1)*(x^2-x+1) := by rw [mul_assoc,tf]
      _ = (a*b)^3*(u*v) := by rw [hu,hv]; ring
      _ = 3*(d*y^3) := by rw [hd,h]; ring
  have dp : 0 < d := by
    by_contra! h0
    rw [show d = 0 by omega,zero_mul] at eq
    omega
  have dx : d < x := by
    apply Nat.lt_of_mul_lt_mul_right (a := y^3)
    nlinarith [Nat.mul_le_mul_left x (show x^2+1 ≤ y^3 by omega)]
  exact ⟨x-d, by omega, by omega, by rwa [Nat.sub_sub_self dx.le]⟩

#print axioms exact_test
end CubicSearch

