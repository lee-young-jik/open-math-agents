import OMAStatements.S_mo_442843

open OMA.S_mo_442843

private theorem size_vec (m : ℕ) : Nat.card (Vec m) = 2^m := by
  change Nat.card (Fin m → ZMod 2) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

private theorem exists_probe {n m : ℕ} (hn : Odd n) (H : Subgroup (Ambient n m))
    (h : Nat.card H = 2^(m+2)) :
    probe bit 1 ∈ H ∨ probe 1 bit ∈ H ∨ probe bit bit ∈ H := by
  by_contra! bad
  let p : H →* Base n m := (MonoidHom.fst _ _).comp H.subtype
  have inj : Function.Injective p := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨⟨x,a,b⟩,hx⟩ e
    change x = 1 at e
    subst x
    have casesB : ∀ u : Bit, u = 1 ∨ u = bit := by decide
    rcases casesB a with rfl | rfl <;> rcases casesB b with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exact False.elim (bad.2.1 hx)
    · exact False.elim (bad.1 hx)
    · exact False.elim (bad.2.2 hx)
  have div := p.range.card_subgroup_dvd_card
  rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, h, Nat.card_prod,
    DihedralGroup.nat_card, size_vec] at div
  apply hn.not_two_dvd_nat
  apply Nat.dvd_of_mul_dvd_mul_right (show 0 < 2 * 2^m by positivity)
  convert div using 1 <;> ring

private theorem size_prod {A B : Type} [Group A] [Group B] (U : Subgroup A) (W : Subgroup B) :
    Nat.card (U.prod W) = Nat.card U * Nat.card W := by
  rw [Nat.card_congr (U.prodEquiv W).toEquiv, Nat.card_prod]

private theorem many {n m : ℕ} (S : Finset (Ambient n m))
    (h : ∀ v : Vec m, ((1,v),1,1) ∈ Subgroup.closure (S : Set (Ambient n m))) :
    m ≤ S.card := by
  classical
  let π (x : Ambient n m) := x.1.2.toAdd
  let T := S.image π
  let P := Submodule.span (ZMod 2) (T : Set (Fin m → ZMod 2))
  have incl (x : Ambient n m) (hx : x ∈ Subgroup.closure (S : Set (Ambient n m))) :
      π x ∈ P := by
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact Submodule.subset_span (Finset.mem_image_of_mem π hy)
    | one => exact P.zero_mem
    | mul a b _ _ ha hb => exact P.add_mem ha hb
    | inv a _ ha => exact P.neg_mem ha
  have top : P = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    exact incl _ (h (Multiplicative.ofAdd v))
  have b := finrank_span_le_card (R := ZMod 2) (T : Set (Fin m → ZMod 2))
  change Module.finrank (ZMod 2) P ≤ _ at b
  rw [top] at b
  exact le_trans (by simpa using b : m ≤ T.card) Finset.card_image_le

theorem OMA.solution : type_of% @OMA.S_mo_442843.main := by
  intro n m hn
  constructor
  · intro H hc Y _ f hf
    have test (x : Ambient n m) : f 1 = f x ↔ x ∈ H := by
      simpa using hf 1 x
    have nb : bit ≠ 1 := by decide
    dsimp only [pick]
    split
    · rename_i e
      exact ⟨fun eq => nb (congrArg (fun x : Ambient n m => x.2.1) eq), (test _).mp e⟩
    · rename_i a
      split
      · rename_i e
        exact ⟨fun eq => nb (congrArg (fun x : Ambient n m => x.2.2) eq), (test _).mp e⟩
      · rename_i b
        exact ⟨fun eq => nb (congrArg (fun x : Ambient n m => x.2.1) eq),
          ((exists_probe hn H hc).resolve_left (mt (test _).mpr a)).resolve_left (mt (test _).mpr b)⟩
  · intro K hk Y f hf
    let H : Subgroup (Ambient n m) := (K.prod ⊤).prod (Subgroup.prod ⊤ ⊥)
    refine ⟨H, ?_, ?_, ?_⟩
    · have hb : Nat.card Bit = 2 := Nat.card_zmod 2
      simp only [H, size_prod, Subgroup.card_bot, Subgroup.card_top, size_vec, hk, hb]
      ring
    · intro x y
      simp only [H, liftOracle, Prod.mk.injEq, hf x.1.1 y.1.1, Subgroup.mem_prod,
        Subgroup.mem_top, Subgroup.mem_bot, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_inv, Prod.snd_inv, and_true, true_and, inv_mul_eq_one]
    · intro S hs
      constructor
      · let p : Ambient n m →* DihedralGroup n :=
          (MonoidHom.fst _ _).comp (MonoidHom.fst _ _)
        change Subgroup.closure (p '' (S : Set (Ambient n m))) = K
        rw [← MonoidHom.map_closure, hs]
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy.1.1
        · intro hx
          exact ⟨((x,1),1,1), ⟨⟨hx, trivial⟩, trivial, rfl⟩, rfl⟩
      · apply many S
        intro v
        rw [hs]
        exact ⟨⟨K.one_mem, trivial⟩, trivial, rfl⟩
