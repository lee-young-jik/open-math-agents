import OMAStatements.S_mo_515636

open OMA.S_mo_515636

private lemma bracketOK (p : Task) (hp : valid p) (d : ℕ) :
    fits p d (bisect p d) := by
  induction d with
  | zero =>
    rw [bisect]
    exact ⟨le_rfl, hp.1, le_rfl, by simp, hp.2.2⟩
  | succ d ih =>
    obtain ⟨ha,hb,hc,hw,hs⟩ := ih
    rw [bisect, halve]
    split
    · rename_i h
      refine ⟨ha, by dsimp; linarith, by dsimp; linarith, ?_, h⟩
      dsimp
      rw [pow_succ]
      linarith
    · rename_i h
      refine ⟨by dsimp; linarith, by dsimp; linarith, hc, ?_, ?_⟩
      · dsimp
        rw [pow_succ]
        linarith
      · unfold crosses at *
        dsimp only at *
        rcases hs with h' | h'
        · exact Or.inl ⟨le_of_not_gt (fun e => h (Or.inl ⟨h'.1,e.le⟩)),h'.2⟩
        · exact Or.inr ⟨h'.1,le_of_not_gt (fun e => h (Or.inr ⟨e.le,h'.2⟩))⟩

private lemma hasRoot (p : Task) (hp : valid p) (b : Box) (d : ℕ) (h : fits p d b) :
    ∃ x ∈ Set.Icc b.1 b.2, p.f x = 0 := by
  have c := hp.2.1.mono (Set.Icc_subset_Icc h.1 h.2.2.1)
  rcases h.2.2.2.2 with w|w
  · exact intermediate_value_Icc h.2.1 c w
  · exact intermediate_value_Icc' h.2.1 c w

private lemma probeSpec (p : Task) (d : ℕ) (bs : List Box) :
    (probe p d bs).2 ≤ 2 * bs.length ∧
    (∀ b, (probe p d bs).1 = some b → fits p d b) ∧
    ((probe p d bs).1 = none → ∀ b ∈ bs, ¬ fits p d b) := by
  induction bs with
  | nil => simp [probe]
  | cons a bs ih =>
    by_cases h : fits p d a
    · simp [probe,h, Nat.mul_add]
    · simp only [probe,if_neg h,List.length_cons]
      refine ⟨by omega,ih.2.1,?_⟩
      intro e b hb
      rcases List.mem_cons.mp hb with rfl|w
      · exact h
      exact ih.2.2 e b w

private def fresh (d : ℕ) (t : Table) (p : Task) : Prop :=
  ∀ b ∈ t (key p), ¬ fits p d b

private noncomputable def left (P : Finset Task) (d : ℕ) (t : Table) : Finset Task := by
  classical
  exact P.filter (fresh d t)

private def inv (P : Finset Task) (d : ℕ) (t : Table) : Prop :=
  ∀ q, (t (key q)).length + bucket (left P d t) q ≤ bucket P q

private lemma learn (P : Finset Task) (d : ℕ) (t : Table) (p : Task)
    (mem : p ∈ P) (hp : valid p) (miss : fresh d t p) (good : inv P d t) :
    let u := insertBox t p (bisect p d)
    inv P d u ∧ (left P d u).card < (left P d t).card := by
  classical
  let u := insertBox t p (bisect p d)
  have old : p ∈ left P d t := Finset.mem_filter.mpr ⟨mem,miss⟩
  have out : p ∉ left P d u := by
    intro h
    have m : bisect p d ∈ u (key p) := by simp [u, insertBox]
    exact (Finset.mem_filter.mp h).2 _ m (bracketOK p hp d)
  have sub : left P d u ⊆ left P d t := by
    intro q h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨a,?_⟩
    intro c hc
    apply b c
    unfold u insertBox
    split
    · exact List.mem_cons_of_mem _ hc
    exact hc
  refine ⟨?_, Finset.card_lt_card ⟨sub, fun e => out (e old)⟩⟩
  intro q
  have g := good q
  let f := fun z => key z = key q
  have s : (left P d u).filter f ⊆ (left P d t).filter f :=
    Finset.filter_subset_filter f sub
  change (u (key q)).length + ((left P d u).filter f).card ≤ bucket P q
  change (t (key q)).length + ((left P d t).filter f).card ≤ bucket P q at g
  by_cases e : key q = key p
  · have strict : ((left P d u).filter f).card < ((left P d t).filter f).card := by
      refine Finset.card_lt_card ⟨s,fun rev => out ?_⟩
      exact (Finset.mem_filter.mp (rev (Finset.mem_filter.mpr ⟨old,e.symm⟩))).1
    have len : (u (key q)).length = (t (key q)).length + 1 := by
      simp only [u,insertBox,if_pos e,List.length_cons]
    omega
  have le := Finset.card_le_card s
  have eq : u (key q) = t (key q) := by simp only [u,insertBox,if_neg e]
  rw [eq]
  omega

private lemma account (P : Finset Task) (d : ℕ) (t : Table) (p : Task)
    (mem : p ∈ P) (hp : valid p) (good : inv P d t) :
    inv P d (solve d t p).2.2 ∧
    (solve d t p).2.1 + d * (left P d (solve d t p).2.2).card ≤
      3 + 2 * bucket P p + d * (left P d t).card := by
  have z := probeSpec p d (t (key p))
  have g := good p
  unfold solve
  dsimp only
  cases e : (probe p d (t (key p))).1 with
  | some b =>
    simp only
    exact ⟨good, by omega⟩
  | none =>
    obtain ⟨ok,lt⟩ := learn P d t p mem hp (z.2.2 e) good
    have l := Nat.mul_le_mul_left d lt
    rw [Nat.mul_succ] at l
    exact ⟨ok,by dsimp; omega⟩

private lemma total (P : Finset Task) (d : ℕ) (xs : List Task) (t : Table)
    (mem : ∀ p ∈ xs, p ∈ P ∧ valid p) (good : inv P d t) :
    calls d t xs ≤ budget P xs + d * (left P d t).card := by
  induction xs generalizing t with
  | nil => simp [calls,budget]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := mem p (List.mem_cons_self ..)
    obtain ⟨g,c⟩ := account P d t p a b good
    have tail := ih _ (fun q h => mem q (List.mem_cons_of_mem _ h)) g
    simp only [calls,budget,List.map_cons,List.sum_cons] at *
    omega

private lemma cold (P : Finset Task) (d : ℕ) (xs : List Task)
    (mem : ∀ p ∈ xs, p ∈ P ∧ valid p) :
    calls d (fun _ => []) xs ≤ budget P xs + d * P.card := by
  have eq : left P d (fun _ => []) = P := by
    classical
    ext
    simp [left,fresh]
  have g : inv P d (fun _ => []) := fun q => by simp [eq]
  simpa only [eq] using total P d xs _ mem g

private lemma inside (p : Task) (hp : valid p) (z : ℝ)
    (hz : z ∈ Set.Icc p.dom.1 p.dom.2) (fz : p.f z = 0) (h : regular p) (n : ℕ) :
    iterateChord p n ∈ Set.Icc p.dom.1 p.dom.2 ∧
    |iterateChord p n - z| ≤ (p.dom.2 - p.dom.1) / 2048^n := by
  obtain ⟨a,b⟩ := hz
  induction n with
  | zero =>
    simp only [iterateChord,pow_zero,div_one]
    exact ⟨⟨le_rfl,hp.1⟩, abs_le.mpr ⟨by linarith,by linarith⟩⟩
  | succ n ih =>
    have e := h.2 _ ih.1 z ⟨a,b⟩
    have fix : chord p z = z := by simp [chord,fz]
    rw [fix] at e
    have w := abs_le.mp (e.trans (div_le_div_of_nonneg_right ih.2 (by norm_num)))
    rw [iterateChord, pow_succ, div_mul_eq_div_div]
    unfold clip
    constructor
    · exact ⟨le_max_left ..,max_le hp.1 (min_le_left ..)⟩
    · have pos := (abs_nonneg _).trans (e.trans (div_le_div_of_nonneg_right ih.2 (by norm_num)))
      apply abs_le.mpr
      constructor
      · apply le_sub_iff_add_le.mpr
        exact le_max_of_le_right (le_min (by linarith) (by linarith))
      · apply sub_le_iff_le_add.mpr
        exact max_le (by linarith) (min_le_of_right_le (by linarith))

private lemma quick (p : Task) (hp : valid p) (h : regular p) :
    fits p 40 (guess p) := by
  obtain ⟨z,hz,fz⟩ := hasRoot p hp _ 0 (bracketOK p hp 0)
  change z ∈ Set.Icc p.dom.1 p.dom.2 at hz
  have v := abs_le.mp (inside p hp z hz fz h 4).2
  have a := hz.1
  have b := hz.2
  have l : (guess p).1 ≤ z := by
    apply max_le a
    linarith
  have r : z ≤ (guess p).2 := by
    apply le_min b
    linarith
  have u : p.dom.1 ≤ (guess p).1 := le_max_left ..
  have w : (guess p).2 ≤ p.dom.2 := min_le_left ..
  refine ⟨u,l.trans r,w,?_,?_⟩
  · have i : iterateChord p 4 - (p.dom.2 - p.dom.1) / 2^41 ≤ (guess p).1 :=
      le_max_right ..
    have j : (guess p).2 ≤ iterateChord p 4 + (p.dom.2 - p.dom.1) / 2^41 :=
      min_le_right ..
    linarith
  · have li : (guess p).1 ∈ Set.Icc p.dom.1 p.dom.2 := ⟨u,l.trans b⟩
    have ri : (guess p).2 ∈ Set.Icc p.dom.1 p.dom.2 := ⟨a.trans r,w⟩
    rcases h.1 with m | m
    · exact Or.inl ⟨(m li hz l).trans fz.le,fz.ge.trans (m hz ri r)⟩
    · exact Or.inr ⟨(m hz ri r).trans fz.le,fz.ge.trans (m li hz l)⟩

private lemma price (xs : List OMA.S_mo_515636.Task) (h : ∀ p ∈ xs, valid p) :
    expense xs ≤ 7 * xs.length + 40 * exceptions xs := by
  classical
  induction xs with
  | nil => simp [expense,exceptions]
  | cons p xs ih =>
    have t := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have a := h p (List.mem_cons_self ..)
    simp only [expense,exceptions,List.map_cons,List.sum_cons,List.length_cons] at t ⊢
    by_cases g : regular p
    · rw [if_pos g,single,if_pos (quick p a g)]
      dsimp
      omega
    · rw [if_neg g,single]
      split <;> dsimp <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_515636.main := by
  refine ⟨?_,price,?_,?_,cold,?_,?_⟩
  · intro p hp
    have v : fits p 40 (single p).1 := by
      unfold single
      split
      · assumption
      · exact bracketOK p hp 40
    refine ⟨v,hasRoot p hp _ 40 v,?_⟩
    intro g
    rw [single,if_pos (quick p hp g)]
  · intro xs h len cap
    have v := price xs h
    omega
  · intro d t p hp
    suffices h : fits p d (solve d t p).1 from ⟨h,hasRoot p hp _ d h⟩
    unfold solve
    dsimp only
    cases e : (probe p d (t (key p))).1 with
    | none => exact bracketOK p hp d
    | some b => exact (probeSpec p d (t (key p))).2.1 b e
  · intro P d xs mem inj
    classical
    have one (p : Task) (h : p ∈ P) : bucket P p = 1 := by
      have e : P.filter (fun q => key q = key p) = {p} := by
        ext q
        simp only [Finset.mem_filter,Finset.mem_singleton]
        exact ⟨fun g => inj g.1 h g.2, by rintro rfl;exact ⟨h,rfl⟩⟩
      simp [bucket,e]
    have eq : budget P xs = 5 * xs.length := by
      induction xs with
      | nil => simp [budget]
      | cons p xs ih =>
        have l := ih (fun q h => mem q (List.mem_cons_of_mem _ h))
        have k := one p (mem p (List.mem_cons_self ..)).1
        simp only [budget,List.map_cons,List.sum_cons,k,List.length_cons] at *
        omega
    rw [← eq]
    exact cold P d xs mem
  · intro P xs r mem cap _len lim large
    have h := cold P 40 xs mem
    omega
