import OMAReductions.R_arxiv_2610_32789_R1
import Mathlib

/-!
For distance two, consecutive labels q*n+i separate all signed changes on
two coordinates. A largest checksum fiber avoids every distance-two edge.
This verifies the radius-two lower bound, already known in the literature.
The remaining two hypotheses isolate the binary and nonbinary cases.
-/

open scoped BigOperators
open OMA.S_arxiv_2610_32789 Asymptotics Filter

namespace OMA.R_arxiv_2610_32789_R1_H2_R1

theorem lower_exact_two (q : ℕ) (hq : 2 ≤ q) :
    (fun n : ℕ => (q : ℝ) ^ n / (n : ℝ)) =O[atTop] (fun n : ℕ => (T q n 2 : ℝ)) := by
  let label {n : ℕ} (q : ℕ) (i : Fin n) : ℤ := (q : ℤ) * n + i.val
  let modulus (q n : ℕ) : ℕ := 2 * q * (q + 1) * n + 1
  let syndrome {n q : ℕ} (x : Fin n → Fin q) : ℤ :=
    (∑ i, (x i).val * label q i) % modulus q n

  have label_pos {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (i : Fin n) :
      0 < label q i := by
    have a : (0 : ℤ) < q := by omega
    have b : (0 : ℤ) < n := by omega
    have c : (0 : ℤ) ≤ i.val := by omega
    exact add_pos_of_pos_of_nonneg (mul_pos a b) c

  have label_le {n q : ℕ} (i : Fin n) : label q i ≤ ((q : ℤ) + 1) * n := by
    have hi : (i.val : ℤ) ≤ n := by exact_mod_cast i.isLt.le
    unfold label
    linarith

  have weighted_lt {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (i j : Fin n)
      {a b : ℤ} (ha : 0 ≤ a) (hb : a < b) (hq' : a < q) :
      a * label q i < b * label q j := by
    have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
    have hqz : (0 : ℤ) < q := by omega
    have hnz : (0 : ℤ) < n := by omega
    have hi0 : (0 : ℤ) ≤ i.val := by omega
    have hj0 : (0 : ℤ) ≤ j.val := by omega
    have hc : a * i.val < (q : ℤ) * n :=
      (mul_lt_mul_of_pos_right hq' hnz).trans_le' (mul_le_mul_of_nonneg_left hi.le ha)
    have hd : a + 1 ≤ b := by omega
    have hqnp : (0 : ℤ) ≤ q * (n : ℤ) := (mul_pos hqz hnz).le
    have hbpos : (0 : ℤ) ≤ b := le_trans ha hb.le
    have he := mul_le_mul_of_nonneg_right hd hqnp
    have hf := mul_nonneg hbpos hj0
    unfold label
    nlinarith only [hc, he, hf]

  have distinct_syndrome {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
      {x y : Fin n → Fin q} (hd : hammingDist x y = 2) :
      syndrome x ≠ syndrome y := by
    classical
    let D := Finset.univ.filter (fun i => x i ≠ y i)
    obtain ⟨i, j, hij, hD⟩ := Finset.card_eq_two.mp (show D.card = 2 from hd)
    let δ (k : Fin n) : ℤ := (x k).val - (y k).val
    have hu : δ i ≠ 0 := by
      intro h
      have hi : i ∈ D := by rw [hD]; simp
      exact (Finset.mem_filter.mp hi).2 (Fin.ext (by dsimp [δ] at h; omega))
    have hv : δ j ≠ 0 := by
      intro h
      have hj : j ∈ D := by rw [hD]; simp
      exact (Finset.mem_filter.mp hj).2 (Fin.ext (by dsimp [δ] at h; omega))
    have diff :
        (∑ k : Fin n, (x k).val * label q k) - (∑ k : Fin n, (y k).val * label q k) =
          δ i * label q i + δ j * label q j := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      change (∑ k : Fin n, δ k * label q k) = _
      have hs : (∑ k ∈ D, δ k * label q k) = ∑ k : Fin n, δ k * label q k := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        have hxy : x k = y k := by
          by_contra he
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
        simp [δ, hxy]
      rw [← hs, hD, Finset.sum_insert (by simpa using hij), Finset.sum_singleton]
    have small (k : Fin n) : |δ k| < (q : ℤ) := by
      have hx := (x k).isLt
      have hy := (y k).isLt
      rw [abs_lt]
      dsimp [δ]
      omega
    have bound (k : Fin n) : |δ k * label q k| ≤ (q : ℤ) * (q + 1) * n := by
      rw [abs_mul, abs_of_pos (label_pos hn hq k)]
      exact (mul_le_mul (small k).le (label_le k)
        (label_pos hn hq k).le (by omega)).trans_eq (by ring)
    intro hmod
    have hdiv : (modulus q n : ℤ) ∣ δ i * label q i + δ j * label q j := by
      rw [← diff]
      exact Int.modEq_iff_dvd.mp (show (∑ k : Fin n, (y k).val * label q k) ≡
        (∑ k : Fin n, (x k).val * label q k) [ZMOD (modulus q n : ℤ)] from hmod.symm)
    have hsmall : |δ i * label q i + δ j * label q j| < (modulus q n : ℤ) := by
      have hsum := (abs_add_le (δ i * label q i) (δ j * label q j)).trans (add_le_add (bound i) (bound j))
      unfold modulus
      push_cast
      linarith
    have hsmall' : (δ i * label q i + δ j * label q j).natAbs < (modulus q n : ℤ).natAbs := by
      exact_mod_cast (show ((δ i * label q i + δ j * label q j).natAbs : ℤ) <
          ((modulus q n : ℤ).natAbs : ℤ) by
        simpa [Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg (modulus q n))] using hsmall)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hsmall'
    have habs : |δ i| * label q i = |δ j| * label q j := by
      have heq : δ i * label q i = -(δ j * label q j) := by omega
      simpa only [abs_neg, abs_mul, abs_of_pos (label_pos hn hq i),
        abs_of_pos (label_pos hn hq j)] using congrArg abs heq
    rcases lt_trichotomy |δ i| |δ j| with h | h | h
    · exact (weighted_lt hn hq i j (abs_nonneg _) h (small i)).ne habs
    · have he : label q i = label q j := by
        rw [← h] at habs
        exact mul_left_cancel₀ (abs_ne_zero.mpr hu) habs
      exact hij (Fin.ext (by dsimp [label] at he; omega))
    · exact (weighted_lt hn hq j i (abs_nonneg _) h (small j)).ne habs.symm

  have exists_code (q n : ℕ) (hq : 2 ≤ q) (hn : 0 < n) :
      ∃ A : Finset (Fin n → Fin q),
        q ^ n ≤ (2 * q * (q + 1) * n + 1) * A.card ∧
        ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≠ 2 := by
    classical
    let M := modulus q n
    have hM : (0 : ℤ) < M := by unfold M modulus; positivity
    let c (x : Fin n → Fin q) : Fin M :=
      ⟨(syndrome x).toNat, by
        have hlow := Int.emod_nonneg (∑ i, (x i).val * label q i) hM.ne'
        have hhigh := Int.emod_lt_of_pos (∑ i, (x i).val * label q i) hM
        change 0 ≤ syndrome x at hlow
        change syndrome x < (M : ℤ) at hhigh
        omega⟩
    let fiber (z : Fin M) := (Finset.univ : Finset (Fin n → Fin q)).filter (fun x => c x = z)
    obtain ⟨z, _, hz⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M))
      (fun z => (fiber z).card) (by exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
    refine ⟨fiber z, ?_, ?_⟩
    · have hc : q ^ n = ∑ a : Fin M, (fiber a).card := by
        simpa [fiber] using
          (Finset.card_eq_sum_card_fiberwise (f := c)
            (s := (Finset.univ : Finset (Fin n → Fin q))) (t := (Finset.univ : Finset (Fin M)))
            (fun _ _ => Finset.mem_univ _))
      rw [hc]
      exact (Finset.sum_le_sum (fun a _ => hz a (Finset.mem_univ _))).trans_eq (by
        have hcard : (Finset.univ : Finset (Fin M)).card = M := by simp
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        rfl)
    · intro x hx y hy he
      have hval := congrArg Fin.val ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      change (syndrome x).toNat = (syndrome y).toNat at hval
      have hxz : 0 ≤ syndrome x := Int.emod_nonneg _ hM.ne'
      have hyz : 0 ≤ syndrome y := Int.emod_nonneg _ hM.ne'
      exact (distinct_syndrome hn hq he) (by omega)

  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (q : ℝ) * (q + 1) + 1, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro n hn
  obtain ⟨A, hcard, hdist⟩ := exists_code q n hq hn
  have hfree : ((hammingGraph q n 2).induce (A : Set (Fin n → Fin q))).CliqueFree 3 := by
    intro C hC
    obtain ⟨a, b, c, hab, _, _, hCeq⟩ := Finset.card_eq_three.mp hC.card_eq
    have hadj : (hammingGraph q n 2).Adj a.1 b.1 :=
      hC.isClique (by rw [hCeq]; simp) (by rw [hCeq]; simp) hab
    rcases hadj.2 with h | h
    · exact hdist a.1 a.2 b.1 b.2 h
    · exact hdist b.1 b.2 a.1 a.2 h
  have hT : A.card ≤ T q n 2 := by
    apply le_csSup
    · refine ⟨q ^ n, ?_⟩
      rintro k ⟨B, rfl, _⟩
      exact (Finset.card_le_univ B).trans_eq (by simp)
    · exact ⟨A, rfl, hfree⟩
  have hm : 2 * q * (q + 1) * n + 1 ≤ (2 * q * (q + 1) + 1) * n := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add_left hn _
  have hb : q ^ n ≤ (2 * q * (q + 1) + 1) * n * T q n 2 :=
    hcard.trans (Nat.mul_le_mul hm hT)
  have hb' : (q : ℝ) ^ n ≤ (2 * (q : ℝ) * (q + 1) + 1) * n * (T q n 2 : ℝ) := by
    exact_mod_cast hb
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply (div_le_iff₀ hnp).mpr
  linear_combination hb'

def H1 : Prop :=
  ∀ h : ℕ, 2 ≤ h →
    (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ h) =O[atTop] (fun n : ℕ => (T 2 n (2 * h) : ℝ))

def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ h : ℕ, 2 ≤ h →
    (fun n : ℕ => (q : ℝ) ^ n / (n : ℝ) ^ h) =O[atTop] (fun n : ℕ => (T q n (2 * h) : ℝ))

theorem main : H1 → H2 → OMA.R_arxiv_2610_32789_R1.H2 := by
  intro binary nonbinary q hq h hh _
  by_cases h_one : h = 1
  · subst h
    simpa only [pow_one, mul_one] using lower_exact_two q hq
  by_cases h_two : q = 2
  · subst q
    exact binary h (by omega)
  exact nonbinary q (by omega) h (by omega)

end OMA.R_arxiv_2610_32789_R1_H2_R1
