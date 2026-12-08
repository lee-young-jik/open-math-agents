import OMAReductions.R_arxiv_2610_32789_R1_H2_R1
import Mathlib

open scoped BigOperators
open Finset Polynomial

namespace BinaryDistanceAvoidance

private lemma power_sums_detect {ι F : Type*} [Field F]
    (D : Finset ι) (hD : D.Nonempty) (a : ι → F) (ha : Function.Injective a) :
    ¬ ∀ k < D.card, (∑ i ∈ D, a i ^ k) = 0 := by
  classical
  intro hs
  obtain ⟨i, hi⟩ := hD
  let p : F[X] := ∏ j ∈ D.erase i, (X - C (a j))
  have hdeg : p.natDegree < D.card := by
    refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    exact card_erase_lt_of_mem hi
  have hzero : (∑ j ∈ D, p.eval (a j)) = 0 := by
    conv_lhs => arg 2; intro j; rw [p.as_sum_range_C_mul_X_pow' hdeg]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_eq_zero fun k hk => by rw [hs k (mem_range.mp hk), mul_zero]
  have hi0 : p.eval (a i) ≠ 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun he => (mem_erase.mp hj).1 (ha he).symm
  have hj0 (j : ι) (hj : j ∈ D.erase i) : p.eval (a j) = 0 := by
    unfold p
    rw [Polynomial.eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hj (sub_self _)
  rw [← add_sum_erase _ _ hi, Finset.sum_eq_zero hj0, add_zero] at hzero
  exact hi0 hzero

private lemma no_even_distance_in_fiber {F : Type*} [Field F] [CharP F 2]
    {n h : ℕ} (hh : 0 < h) (a : Fin n → F) (ha : Function.Injective a)
    {x y : Fin n → Fin 2}
    (he : ∀ j : Fin h, (∑ i, if x i = 0 then 0 else a i ^ (2 * j.val + 1)) =
      ∑ i, if y i = 0 then 0 else a i ^ (2 * j.val + 1)) :
    hammingDist x y ≠ 2 * h := by
  classical
  intro hd
  let D := univ.filter (fun i : Fin n => x i ≠ y i)
  have hD : D.card = 2 * h := hd
  have ht : (2 : F) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero F 2)
  have twice_zero (z : F) : z + z = 0 := by rw [← two_mul, ht, zero_mul]
  have hodd (j : Fin h) : (∑ i ∈ D, a i ^ (2*j.val+1)) = 0 := by
    have hterm (i : Fin n) :
        (if x i ≠ y i then a i ^ (2*j.val+1) else 0) =
        (if x i = 0 then 0 else a i ^ (2*j.val+1)) +
        (if y i = 0 then 0 else a i ^ (2*j.val+1)) := by
      generalize x i = xi
      generalize y i = yi
      fin_cases xi <;> fin_cases yi <;> simp [twice_zero]
    simp only [D, Finset.sum_filter, hterm, Finset.sum_add_distrib]
    rw [he j, twice_zero]
  have hall : ∀ k < 2*h, (∑ i ∈ D, a i ^ k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hz : k = 0
      · subst k
        simp [hD, Nat.cast_mul, ht]
      by_cases ho : k % 2 = 1
      · let j : Fin h := ⟨k/2, by omega⟩
        convert hodd j using 3
        dsimp [j]
        omega
      · have hk' : k / 2 < 2*h := by omega
        have hhalf := ih (k/2) (by omega) hk'
        have hs := sum_pow_char 2 D (fun i => a i ^ (k/2))
        simp only [hhalf, zero_pow (by decide : (2 : ℕ) ≠ 0), ← pow_mul] at hs
        have heven : k / 2 * 2 = k := by omega
        rw [heven] at hs
        exact hs.symm
  apply power_sums_detect D (card_pos.mp (by omega)) a ha
  simpa only [hD] using hall

/-- A binary family of density at least (2*n)^(-h), with no distance-2*h edges. -/
theorem exists_code (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    ∃ A : Finset (Fin n → Fin 2), 2^n ≤ (2*n)^h * A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≠ 2*h := by
  classical
  let m := Nat.log 2 n + 1
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 m
  let : Fintype F := Fintype.ofFinite F
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hF : Fintype.card F = 2^m := Fintype.card_eq_nat_card.trans (GaloisField.card 2 m hm)
  have hnF : n ≤ Fintype.card F := by
    rw [hF]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).le
  have hbound : Fintype.card F ≤ 2*n := by
    rw [hF]
    change 2^(Nat.log 2 n + 1) ≤ 2*n
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  let a : Fin n ↪ F := (Fin.castLEEmb hnF).trans (Fintype.equivFin F).symm.toEmbedding
  let s (x : Fin n → Fin 2) (j : Fin h) : F :=
    ∑ i, if x i = 0 then 0 else a i ^ (2*j.val+1)
  let fiber (p : Fin h → F) := (univ : Finset (Fin n → Fin 2)).filter (fun x => s x = p)
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image (univ : Finset (Fin h → F))
    (fun p => (fiber p).card) (by exact ⟨fun _ => 0, mem_univ _⟩)
  refine ⟨fiber z, ?_, ?_⟩
  · have he : 2^n = ∑ p : Fin h → F, (fiber p).card := by
      simpa [fiber] using (card_eq_sum_card_fiberwise (f := s)
        (s := (univ : Finset (Fin n → Fin 2))) (t := (univ : Finset (Fin h → F)))
        (fun _ _ => mem_univ _))
    rw [he]
    calc
      _ ≤ ∑ _p : Fin h → F, (fiber z).card :=
        sum_le_sum (fun p _ => hz p (mem_univ _))
      _ = (Fintype.card F)^h * (fiber z).card := by
        have hc : (univ : Finset (Fin h → F)).card = (Fintype.card F)^h := by simp
        rw [sum_const, hc, nsmul_eq_mul]
        rfl
      _ ≤ (2*n)^h * (fiber z).card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbound _)
  · intro x hx y hy
    apply no_even_distance_in_fiber hh a a.injective
    intro j
    exact congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) j

end BinaryDistanceAvoidance

open OMA.S_arxiv_2610_32789 Asymptotics Filter

namespace BinaryDistanceAvoidance

/-- Binary fixed even distances have the conjectured order of lower bound. -/
theorem binary_lower (h : ℕ) (hh : 0 < h) :
    (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ h) =O[atTop] (fun n : ℕ => (T 2 n (2*h) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 : ℝ)^h, Filter.eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro n hn
  obtain ⟨A, hcard, hdist⟩ := exists_code n h hn hh
  have hfree : ((hammingGraph 2 n (2*h)).induce (A : Set (Fin n → Fin 2))).CliqueFree 3 := by
    intro C hC
    obtain ⟨a, b, c, hab, _, _, hCeq⟩ := Finset.card_eq_three.mp hC.card_eq
    have hadj : (hammingGraph 2 n (2*h)).Adj a.1 b.1 :=
      hC.isClique (by rw [hCeq]; simp) (by rw [hCeq]; simp) hab
    rcases hadj.2 with hd | hd
    · exact hdist a.1 a.2 b.1 b.2 hd
    · exact hdist b.1 b.2 a.1 a.2 hd
  have hT : A.card ≤ T 2 n (2*h) := by
    apply le_csSup
    · refine ⟨2 ^ n, ?_⟩
      rintro k ⟨B, rfl, _⟩
      exact (Finset.card_le_univ B).trans_eq (by simp)
    · exact ⟨A, rfl, hfree⟩
  have hb : 2 ^ n ≤ (2*n)^h * T 2 n (2*h) :=
    hcard.trans (Nat.mul_le_mul_left _ hT)
  have hb' : (2 : ℝ)^n ≤ (2 * (n : ℝ))^h * (T 2 n (2*h) : ℝ) := by
    exact_mod_cast hb
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply (div_le_iff₀ (pow_pos hnp h)).mpr
  rw [mul_pow] at hb'
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hb'

end BinaryDistanceAvoidance

-- Credit: @lee-young-jik
theorem OMA.solution : OMA.R_arxiv_2610_32789_R1_H2_R1.H1 := by
  intro h hh
  exact BinaryDistanceAvoidance.binary_lower h (by omega)
