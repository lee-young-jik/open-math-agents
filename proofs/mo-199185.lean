import OMAStatements.S_mo_199185

open OMA.S_mo_199185 Polynomial
open scoped Classical

private theorem period_pos (f : ℤ[X]) : 0 < period f := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro j hj
  exact Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1

-- Each prime power q dividing d satisfies q ≤ 2 φ(q) and φ(q) ∣ φ(d).
-- Thus the LCM needs only small entries even when d itself is larger.
private theorem pack (f : ℤ[X]) (d : ℕ) (hd : 0 < d)
    (h : d.totient ≤ budget f) : d ∣ period f := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    have ht := (Nat.le_of_dvd (Nat.totient_pos.mpr hd) (Nat.totient_dvd_of_dvd hk)).trans h
    have hb : p ^ (k+1) ≤ 2 * budget f := by
      rw [Nat.totient_prime_pow_succ hp] at ht
      have hh : p ≤ (p - 1) * 2 := by have := hp.two_le; omega
      rw [pow_succ]
      exact (Nat.mul_le_mul_left (p^k) hh).trans (by rw [← mul_assoc]; omega)
    exact Finset.dvd_lcm (f := id) (b := p^(k+1))
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by exact Nat.one_le_pow _ _ hp.pos, hb⟩, ht⟩)

private theorem mem_nz {f : ℤ[X]} (hf : f.Monic) {x : K} :
    x ∈ nzRoots f ↔ aeval x (f.map (algebraMap ℤ ℚ)) = 0 ∧ x ≠ 0 := by
  simp only [nzRoots, nz, Multiset.mem_toFinset, Multiset.mem_filter, mem_aroots,
    hf.ne_zero, ne_eq, not_false_eq_true, true_and, aeval_map_algebraMap]

-- Every primitive d-th root occurs as a quotient. Conjugating the original
-- pair preserves the polynomial and both nonvanishing and distinctness.
private theorem orbit_bound {f : ℤ[X]} (hf : f.Monic) {x y : K}
    (hx : x ∈ nzRoots f) (hy : y ∈ nzRoots f) (hne : x ≠ y)
    {d : ℕ} (hd : 0 < d) (hz : IsPrimitiveRoot (x / y) d) :
    d.totient ≤ budget f := by
  let : NeZero (d : ℚ) := ⟨by exact_mod_cast hd.ne'⟩
  -- Align the two rational algebra instances using uniqueness.
  have normal_aux (A : Algebra ℚ K) : @Normal ℚ K _ _ A := by
    have ha : A = (AlgebraicClosure.instAlgebra ℚ : Algebra ℚ K) := Subsingleton.elim _ _
    subst A
    exact @IsAlgClosure.normal ℚ K _ _ (AlgebraicClosure.instAlgebra ℚ) (by infer_instance)
  have : Normal ℚ K := normal_aux _
  let pairs := (nzRoots f).offDiag
  have incl : primitiveRoots d K ⊆ pairs.image (fun t => t.1 / t.2) := by
    intro w hw
    have hw' := (mem_primitiveRoots hd).mp hw
    have hc : IsConjRoot ℚ w (x / y) := by
      exact isConjRoot_def.mpr ((hw'.minpoly_eq_cyclotomic_of_irreducible
        (cyclotomic.irreducible_rat hd)).symm.trans
        (hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hd)))
    obtain ⟨σ,hσ⟩ := hc.exists_algEquiv
    have stable (z : K) (az : z ∈ nzRoots f) : σ z ∈ nzRoots f := by
      rw [mem_nz hf] at az ⊢
      exact ⟨by rw [aeval_algHom_apply σ z, az.1, map_zero], (map_ne_zero_iff σ σ.injective).mpr az.2⟩
    exact Finset.mem_image.mpr ⟨(σ x, σ y),
      Finset.mem_offDiag.mpr ⟨stable x hx, stable y hy, σ.injective.ne hne⟩,
      (map_div₀ σ x y).symm.trans hσ⟩
  rw [← hz.card_primitiveRoots]
  exact (Finset.card_le_card incl).trans (Finset.card_image_le.trans
    (le_of_eq (Finset.offDiag_card (nzRoots f))))

private theorem eq_div {x y : K} (hy : y ≠ 0) (n : ℕ) :
    (x / y) ^ n = 1 ↔ x ^ n = y ^ n := by
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero n hy)]

theorem OMA.solution : type_of% @OMA.S_mo_199185.main := by
  intro f hf
  have collapse (x : K) (hx : x ∈ nzRoots f) (y : K) (hy : y ∈ nzRoots f)
      (n : ℕ) (hn : 0 < n) (h : x ^ n = y ^ n) : x ^ period f = y ^ period f := by
    by_cases he : x = y
    · rw [he]
    have heq := eq_div (x := x) ((mem_nz hf).mp hy).2
    have hpos := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one ((heq n).mpr h)) hn
    exact (heq _).mp (orderOf_dvd_iff_pow_eq_one.mp
      (pack f _ hpos (orbit_bound hf hx hy he hpos (IsPrimitiveRoot.orderOf _))))
  have criterion : degenerate f ↔ width f (period f) < (nzRoots f).card := by
    unfold width
    rw [lt_iff_le_and_ne, and_iff_right Finset.card_image_le, ne_eq, Finset.card_image_iff]
    constructor
    · rintro ⟨x,hx,y,hy,ne,n,hn,h⟩ inj
      exact ne (inj hx hy (collapse x hx y hy n hn ((eq_div ((mem_nz hf).mp hy).2 n).mp h)))
    · intro h
      by_contra hn
      apply h
      intro x hx y hy he
      by_contra ne
      exact hn ⟨x,hx,y,hy,ne,period f,period_pos f,(eq_div ((mem_nz hf).mp hy).2 _).mpr he⟩
  refine ⟨period_pos f, ?_, criterion, ?_⟩
  · intro n hn x hx y hy
    have he := eq_div (x := x) ((mem_nz hf).mp hy).2
    rw [← he (n.gcd _), pow_gcd_eq_one, he, he]
    exact ⟨fun h => ⟨h, collapse x hx y hy n hn h⟩, And.left⟩
  · have hle : width f (period f) ≤ (nzRoots f).card := Finset.card_image_le
    have hle' : (nzRoots f).card ≤ (nz f).card := Multiset.toFinset_card_le _
    have hnod : (nzRoots f).card = (nz f).card ↔ (nz f).Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup
    rw [criterion, ← hnod]
    omega
