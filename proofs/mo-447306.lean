import OMAStatements.S_mo_447306

/-!
Density comparison for MathOverflow 447306.
The parity words of a separated set form a distance-four code. The sum
modulo four distinguishes the two possible lifts of each parity word.
-/

open scoped BigOperators

namespace OMA.S_mo_447306

private def parityWord {n : ℕ} (v : IntVector (Fin n)) : BinaryWord (Fin n) :=
  fun i => decide (v i % 2 = 1)

private def upperResidue {n : ℕ} (v : IntVector (Fin n)) : Bool :=
  decide (2 ≤ (∑ i, v i) % 4)

private lemma parityWord_ne_iff {n : ℕ} (x y : IntVector (Fin n)) (i : Fin n) :
    parityWord x i ≠ parityWord y i ↔ (x i - y i) % 2 = 1 := by
  by_cases hx : x i % 2 = 1 <;> by_cases hy : y i % 2 = 1 <;>
    simp [parityWord, hx, hy] <;> omega

private lemma short_of_close_parity {n : ℕ} (x y : IntVector (Fin n))
    (hne : parityWord x ≠ parityWord y) (hclose : hammingDist (parityWord x) (parityWord y) < 4) :
    hasShortRepresentative (x - y) := by
  classical
  have hsome : ∃ j, parityWord x j ≠ parityWord y j := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hsome
  let z : IntVector (Fin n) := fun i => if parityWord x i ≠ parityWord y i then 1 else 0
  let d : ℤ := ∑ i : Fin n, (x i - y i - z i)
  have hEven (i : Fin n) : 2 ∣ x i - y i - z i := by
    by_cases hi : parityWord x i ≠ parityWord y i
    · have hodd := (parityWord_ne_iff x y i).mp hi
      simp only [z, if_pos hi]
      omega
    · have hnotOdd : (x i - y i) % 2 ≠ 1 := fun h => hi ((parityWord_ne_iff x y i).mpr h)
      simp only [z, if_neg hi]
      omega
  have hd : 2 ∣ d := Finset.dvd_sum fun i _ => hEven i
  let correction : ℤ := if 4 ∣ d then 0 else 2
  have hc : correction = 0 ∨ correction = 2 := by
    by_cases h : 4 ∣ d <;> simp [correction, h]
  let w : IntVector (Fin n) := fun i => z i - if i = j then correction else 0
  have hFour : 4 ∣ d + correction := by
    by_cases h : 4 ∣ d
    · simp [correction, h]
    · simp only [correction, if_neg h]
      omega
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro i
    change 2 ∣ x i - y i - w i
    have hi := hEven i
    by_cases hij : i = j
    · simp only [w, if_pos hij]
      rcases hc with h | h <;> omega
    · simpa only [w, if_neg hij, sub_zero] using hi
  · change 4 ∣ ∑ i : Fin n, (x i - y i - w i)
    have hsum :
        (∑ i : Fin n, (x i - y i - w i)) =
          ∑ i : Fin n, ((x i - y i - z i) + if i = j then correction else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      dsimp only [w]
      ring
    rw [hsum, Finset.sum_add_distrib]
    simpa [d] using hFour
  · have hs (i : Fin n) : w i ^ 2 = z i := by
      by_cases hij : i = j
      · subst i
        rcases hc with hc | hc <;> norm_num [w, z, hj, hc]
      · by_cases hi : parityWord x i ≠ parityWord y i <;> norm_num [w, hij, z, hi]
    simp_rw [hs]
    have hweight : (∑ i : Fin n, z i) = (hammingDist (parityWord x) (parityWord y) : ℤ) := by
      unfold hammingDist
      dsimp only [z]
      rw [← Finset.sum_filter]
      simp
    rw [hweight]
    exact_mod_cast hclose

private def encode {n : ℕ} (x : IntVector (Fin n)) : BinaryWord (Fin n) × Bool :=
  (parityWord x, upperResidue x)

private lemma encode_injOn_separated {n : ℕ} {C : Finset (IntVector (Fin n))}
    (hC : IsSeparated C) : Set.InjOn encode (C : Set (IntVector (Fin n))) := by
  intro x hx y hy he
  by_contra hne
  have hp : parityWord x = parityWord y := congrArg Prod.fst he
  have hb : upperResidue x = upperResidue y := congrArg Prod.snd he
  have hc (i : Fin n) : 2 ∣ x i - y i := by
    have hnotOdd : (x i - y i) % 2 ≠ 1 := by
      intro h
      exact (parityWord_ne_iff x y i).mpr h (congrFun hp i)
    omega
  have hsum2 : 2 ∣ (∑ i, x i) - (∑ i, y i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => hc i
  have hsum4 : 4 ∣ (∑ i, x i) - (∑ i, y i) := by
    dsimp only [upperResidue] at hb
    by_cases h : 2 ≤ (∑ i, x i) % 4 <;>
      by_cases k : 2 ≤ (∑ i, y i) % 4 <;> simp [h, k] at hb <;> omega
  apply hC x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, by simp⟩
  · intro i
    simpa using hc i
  · simp only [Pi.sub_apply, sub_zero]
    rwa [Finset.sum_sub_distrib]

private lemma parityImage_binary {n : ℕ} {C : Finset (IntVector (Fin n))}
    (hC : IsSeparated C) : IsBinaryCode (C.image parityWord) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  by_contra! hclose
  have hne : x ≠ y := fun h => hab (congrArg parityWord h)
  exact hC x hx y hy hne (short_of_close_parity x y hab hclose)

private lemma encode_subset_product {n : ℕ} (C : Finset (IntVector (Fin n))) :
    C.image encode ⊆ (C.image parityWord) ×ˢ (Finset.univ : Finset Bool) := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩

private lemma card_le_twice_parityImage {n : ℕ} {C : Finset (IntVector (Fin n))}
    (hC : IsSeparated C) : C.card ≤ 2 * (C.image parityWord).card := by
  have hbound := Finset.card_le_card (encode_subset_product C)
  have hcard := Finset.card_image_of_injOn (encode_injOn_separated hC)
  rw [hcard, Finset.card_product] at hbound
  simpa [Nat.mul_comm] using hbound

/-- At the upper bound the encoding uses both residues over every parity word. -/
private lemma all_lifts_at_equality {n : ℕ} {C : Finset (IntVector (Fin n))}
    (hC : IsSeparated C) (hcard : C.card = 2 * (C.image parityWord).card) :
    C.image encode = (C.image parityWord) ×ˢ (Finset.univ : Finset Bool) := by
  apply Finset.eq_of_subset_of_card_le (encode_subset_product C)
  rw [Finset.card_image_of_injOn (encode_injOn_separated hC), hcard, Finset.card_product]
  simp [Nat.mul_comm]

private def lift {n : ℕ} (j : Fin n) (p : BinaryWord (Fin n) × Bool) : IntVector (Fin n) :=
  fun i => (if p.1 i then 1 else 0) + if i = j ∧ p.2 = true then 2 else 0

private lemma lift_parity {n : ℕ} (j : Fin n) (p : BinaryWord (Fin n) × Bool) :
    parityWord (lift j p) = p.1 := by
  funext i
  by_cases h : i = j ∧ p.2 = true
  · simp only [parityWord, lift, if_pos h]
    cases hi : p.1 i <;> norm_num [hi]
  · simp only [parityWord, lift, if_neg h]
    cases hi : p.1 i <;> norm_num [hi]

private lemma lift_sum {n : ℕ} (j : Fin n) (p : BinaryWord (Fin n) × Bool) :
    (∑ i, lift j p i) = (∑ i : Fin n, if p.1 i then (1 : ℤ) else 0) +
      (if p.2 = true then 2 else 0) := by
  unfold lift
  rw [Finset.sum_add_distrib]
  by_cases h : p.2 = true <;> simp [h]

private lemma lift_injective {n : ℕ} (j : Fin n) : Function.Injective (lift j) := by
  intro p q h
  have hword : p.1 = q.1 := by
    simpa only [lift_parity] using congrArg parityWord h
  apply Prod.ext hword
  have hcoord := congrFun h j
  cases hp : p.2 <;> cases hq : q.2 <;> simp_all [lift]

private lemma even_short_zero {n : ℕ} {z : IntVector (Fin n)}
    (he : ∀ i, 2 ∣ z i) (hshort : (∑ i, z i ^ 2) < 4) : ∀ i, z i = 0 := by
  intro i
  have hle : z i ^ 2 ≤ ∑ k, z k ^ 2 :=
    Finset.single_le_sum (f := fun k => z k ^ 2) (fun k _ => sq_nonneg (z k)) (Finset.mem_univ i)
  have hs : z i ^ 2 < (2 : ℤ) ^ 2 := by norm_num; omega
  obtain ⟨hl, hu⟩ := abs_lt_of_sq_lt_sq' hs (by norm_num)
  have hi := he i
  omega

private lemma distance_le_short_norm {n : ℕ} (x y z : IntVector (Fin n))
    (hz : checkerboard (fun i => x i - y i - z i)) :
    (hammingDist (parityWord x) (parityWord y) : ℤ) ≤ ∑ i, z i ^ 2 := by
  classical
  have hweight :
      (hammingDist (parityWord x) (parityWord y) : ℤ) =
        ∑ i : Fin n, if parityWord x i ≠ parityWord y i then 1 else 0 := by
    unfold hammingDist
    rw [← Finset.sum_filter]
    simp
  rw [hweight]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : parityWord x i ≠ parityWord y i
  · have hodd := (parityWord_ne_iff x y i).mp h
    have heven : 2 ∣ x i - y i - z i := hz.1 i
    have hne : z i ≠ 0 := by omega
    rw [if_pos h, one_le_sq_iff_one_le_abs]
    have hp : 0 < |z i| := abs_pos.mpr hne
    omega
  · simpa only [if_neg h] using sq_nonneg (z i)

private lemma lifts_are_separated {n : ℕ} (j : Fin n) {B : Finset (BinaryWord (Fin n))}
    (hB : IsBinaryCode B) :
    IsSeparated ((B ×ˢ (Finset.univ : Finset Bool)).image (lift j)) := by
  intro x hx y hy hxy hshort
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z, hz, hnorm⟩ := hshort
  change checkerboard (fun i => lift j p i - lift j q i - z i) at hz
  by_cases hword : p.1 = q.1
  · have hb : p.2 ≠ q.2 := fun h => hxy (congrArg (lift j) (Prod.ext hword h))
    have hEven (i : Fin n) : 2 ∣ z i := by
      have hnotOdd : (lift j p i - lift j q i) % 2 ≠ 1 := by
        intro h
        apply (parityWord_ne_iff (lift j p) (lift j q) i).mpr h
        rw [lift_parity, lift_parity, hword]
      have hi : 2 ∣ lift j p i - lift j q i - z i := hz.1 i
      omega
    have hZero := even_short_zero hEven hnorm
    have hsum := hz.2
    simp_rw [hZero, sub_zero] at hsum
    rw [Finset.sum_sub_distrib, lift_sum, lift_sum, hword] at hsum
    cases hp' : p.2 <;> cases hq' : q.2 <;> simp_all
  · have hdist := hB p.1 (Finset.mem_product.mp hp).1 q.1 (Finset.mem_product.mp hq).1 hword
    have hle := distance_le_short_norm (lift j p) (lift j q) z hz
    rw [lift_parity, lift_parity] at hle
    omega

/-- Every binary code gives a separated set of twice the cardinality. -/
theorem exists_double_lift {n : ℕ} (hn : 0 < n) {B : Finset (BinaryWord (Fin n))}
    (hB : IsBinaryCode B) : ∃ C : Finset (IntVector (Fin n)), IsSeparated C ∧
      C.card = 2 * B.card := by
  let j : Fin n := ⟨0, hn⟩
  refine ⟨(B ×ˢ (Finset.univ : Finset Bool)).image (lift j), lifts_are_separated j hB, ?_⟩
  rw [Finset.card_image_of_injective _ (lift_injective j), Finset.card_product]
  simp [Nat.mul_comm]

/-- Every maximum separated set projects to a maximum binary code and uses both lifts. -/
theorem extremal_classification {n : ℕ} (hn : 0 < n) {C : Finset (IntVector (Fin n))}
    (hC : IsSeparated C)
    (hmax : ∀ D : Finset (IntVector (Fin n)), IsSeparated D → D.card ≤ C.card) :
    IsBinaryCode (C.image parityWord) ∧
    (∀ B : Finset (BinaryWord (Fin n)), IsBinaryCode B → B.card ≤ (C.image parityWord).card) ∧
    C.image encode = (C.image parityWord) ×ˢ (Finset.univ : Finset Bool) := by
  have hCode := parityImage_binary hC
  have hBound := card_le_twice_parityImage hC
  obtain ⟨D, hD, hDcard⟩ := exists_double_lift hn hCode
  have hEq : C.card = 2 * (C.image parityWord).card := by
    have h := hmax D hD
    omega
  refine ⟨hCode, ?_, all_lifts_at_equality hC hEq⟩
  intro B hB
  obtain ⟨E, hE, hEcard⟩ := exists_double_lift hn hB
  have h := hmax E hE
  omega

end OMA.S_mo_447306

open OMA.S_mo_447306 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447306.main) := by
  intro h
  obtain ⟨n, _, C, hC, hmore⟩ := h
  exact (not_lt_of_ge (card_le_twice_parityImage hC))
    (hmore (C.image parityWord) (parityImage_binary hC))
