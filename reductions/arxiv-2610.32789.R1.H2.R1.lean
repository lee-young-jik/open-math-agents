import OMAReductions.R_arxiv_2610_32789_R1
import Mathlib

/-!
The distance-two checksum works over every alphabet. For binary alphabets,
a BCH parity-check construction gives the lower bound at every even
distance. Averaging coordinatewise alphabet restrictions transfers lower
bounds to smaller alphabets. It therefore suffices to handle the remaining
even distances over alphabets of size a power of two greater than two.

The checksum and BCH constructions, and the alphabet restriction method,
use ideas from the source paper. The two hypotheses isolate the first
remaining distance, four, and the higher even distances.
-/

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


namespace AlphabetRestriction
open OMA.S_arxiv_2610_32789 Asymptotics Filter
open Finset

/-- Restricting the alphabet cannot decrease the maximum triangle-free density. -/
theorem density_mono {q Q n r : ℕ} (hq : q ≤ Q) (hQ : 0 < Q) :
    q^n * T Q n r ≤ Q^n * T q n r := by
  classical
  let : NeZero Q := ⟨hQ.ne'⟩
  let e : Fin Q ≃ ZMod Q := (ZMod.finEquiv Q).toEquiv
  let s : Fin q ↪ ZMod Q := (Fin.castLEEmb hq).trans e.toEmbedding
  let enc (z : Fin n → ZMod Q) (u : Fin n → Fin q) : Fin n → Fin Q :=
    fun i => e.symm (z i + s (u i))
  have hd (z : Fin n → ZMod Q) (u v : Fin n → Fin q) :
      hammingDist (enc z u) (enc z v) = hammingDist u v := by
    unfold hammingDist
    congr 1
    ext i
    simp [enc, s.injective.eq_iff]
  let S := {k | ∃ B : Finset (Fin n → Fin Q), B.card = k ∧
    ((hammingGraph Q n r).induce (B : Set (Fin n → Fin Q))).CliqueFree 3}
  have hS : S.Nonempty := by
    refine ⟨0, ∅, by simp, ?_⟩
    rw [SimpleGraph.cliqueFree_induce_iff]
    simp [SimpleGraph.cliqueFreeOn_empty]
  have hb : BddAbove S := by
    refine ⟨Q^n, ?_⟩
    rintro k ⟨B, rfl, _⟩
    simpa using card_le_univ B
  obtain ⟨B, hB, hf⟩ := Nat.sSup_mem hS hb
  let f (z : Fin n → ZMod Q) := (univ : Finset (Fin n → Fin q)).filter
    (fun u => enc z u ∈ B)
  have each (z : Fin n → ZMod Q) : (f z).card ≤ T q n r := by
    apply le_csSup
    · refine ⟨q^n, ?_⟩
      rintro k ⟨A, rfl, _⟩
      simpa using card_le_univ A
    · refine ⟨f z, rfl, ?_⟩
      apply SimpleGraph.CliqueFree.comap _ hf
      refine ⟨⟨⟨fun u => ⟨enc z u.1, (mem_filter.mp u.property).2⟩, ?_⟩, ?_⟩⟩
      · intro u v uv
        refine ⟨?_, ?_⟩
        · intro ee
          apply uv.1
          funext i
          exact s.injective (add_left_cancel (e.symm.injective (congrFun ee i)))
        · rcases uv.2 with ha | ha
          · exact Or.inl ((hd z u.1 v.1).trans ha)
          · exact Or.inr ((hd z v.1 u.1).trans ha)
      · intro u v huv
        apply Subtype.ext
        funext i
        have ee := congrFun (congrArg Subtype.val huv) i
        exact s.injective (add_left_cancel (e.symm.injective ee))
  have sumCards : (∑ z, (f z).card) = B.card * q^n := by
    let pairs := (univ : Finset (Fin n → ZMod Q)).sigma f
    let F : (Fin n → ZMod Q) × (Fin n → Fin q) → (Fin n → Fin Q) × (Fin n → Fin q) :=
      fun p => (enc p.1 p.2, p.2)
    let K : ((z : Fin n → ZMod Q) × (Fin n → Fin q)) → (Fin n → Fin Q) × (Fin n → Fin q) :=
      fun p => F (p.1,p.2)
    have he : pairs.card = (B ×ˢ (univ : Finset (Fin n → Fin q))).card := by
      refine card_bij (fun p _ => K p) ?_ ?_ ?_
      · intro p hp
        exact mem_product.mpr ⟨(mem_filter.mp (mem_sigma.mp hp).2).2, mem_univ _⟩
      · intro a ha b hb hab
        obtain ⟨a, u⟩ := a
        obtain ⟨b, v⟩ := b
        have huv : u = v := congrArg Prod.snd hab
        subst v
        congr 1
        funext i
        exact add_right_cancel (e.symm.injective (congrFun (congrArg Prod.fst hab) i))
      · intro w hw
        refine ⟨⟨fun i => e (w.1 i) - s (w.2 i), w.2⟩, ?_, ?_⟩
        · apply mem_sigma.mpr
          refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          simpa [enc] using (mem_product.mp hw).1
        · simp [K, F, enc]
    simpa [pairs] using he
  calc
    q^n * T Q n r = ∑ z, (f z).card := by
      rw [sumCards]
      change q^n * sSup S = B.card * q^n
      rw [← hB, mul_comm]
    _ ≤ ∑ _ : Fin n → ZMod Q, T q n r := sum_le_sum (fun z _ => each z)
    _ = Q^n * T q n r := by simp [ZMod.card]

/-- A lower estimate at a larger alphabet also holds at each smaller nonzero alphabet. -/
theorem lower_of_larger {q Q h : ℕ} (hq : 0 < q) (hQQ : q ≤ Q)
    (hb : (fun n : ℕ => (Q : ℝ)^n / (n : ℝ)^h) =O[atTop]
      (fun n : ℕ => (T Q n (2*h) : ℝ))) :
    (fun n : ℕ => (q : ℝ)^n / (n : ℝ)^h) =O[atTop]
      (fun n : ℕ => (T q n (2*h) : ℝ)) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hb
  have hQ : 0 < Q := hq.trans_le hQQ
  refine Asymptotics.isBigO_iff.mpr ⟨max c 0, ?_⟩
  filter_upwards [hc] with n hn
  simp only [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (T Q n (2*h) : ℝ)),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Q : ℝ)^n / (n : ℝ)^h)] at hn
  simp only [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (T q n (2*h) : ℝ)),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)^n / (n : ℝ)^h)]
  have hcast : (q : ℝ)^n * (T Q n (2*h) : ℝ) ≤ (Q : ℝ)^n * (T q n (2*h) : ℝ) := by
    exact_mod_cast density_mono (n := n) (r := 2*h) hQQ hQ
  have hc' := hn.trans (mul_le_mul_of_nonneg_right (le_max_left c 0)
    (by positivity : (0 : ℝ) ≤ (T Q n (2*h) : ℝ)))
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (Q : ℝ)^n)
  calc
    _ = (q : ℝ)^n * ((Q : ℝ)^n / (n : ℝ)^h) := by ring
    _ ≤ (q : ℝ)^n * (max c 0 * (T Q n (2*h) : ℝ)) :=
      mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = max c 0 * ((q : ℝ)^n * (T Q n (2*h) : ℝ)) := by ring
    _ ≤ max c 0 * ((Q : ℝ)^n * (T q n (2*h) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcast (le_max_right c 0)
    _ = _ := by ring

end AlphabetRestriction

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
  ∀ m : ℕ, 2 ≤ m →
    (fun n : ℕ => ((2^m : ℕ) : ℝ)^n / (n : ℝ)^2) =O[atTop]
      (fun n : ℕ => (T (2^m) n 4 : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ h : ℕ, 3 ≤ h →
    (fun n : ℕ => ((2^m : ℕ) : ℝ)^n / (n : ℝ)^h) =O[atTop]
      (fun n : ℕ => (T (2^m) n (2*h) : ℝ))

theorem main : H1 → H2 → OMA.R_arxiv_2610_32789_R1.H2 := by
  intro distFour higher q hq h hh _
  by_cases hOne : h = 1
  · subst h
    simpa only [pow_one, mul_one] using lower_exact_two q hq
  by_cases qTwo : q = 2
  · subst q
    exact BinaryDistanceAvoidance.binary_lower h (by omega)
  apply AlphabetRestriction.lower_of_larger
    (Q := 2^q) (by omega) q.lt_two_pow_self.le
  by_cases hTwo : h = 2
  · subst h
    exact distFour q hq
  · exact higher q hq h (by omega)

end OMA.R_arxiv_2610_32789_R1_H2_R1
