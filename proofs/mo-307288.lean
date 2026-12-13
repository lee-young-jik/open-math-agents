import OMAStatements.S_mo_307288

open OMA.S_mo_307288

variable {a b k q : ℕ}

private def Holds (u : Tape a b k) (c : Clause a b k) : Prop :=
  ∀ z ∈ c, u z.1 z.2.1 = z.2.2

private lemma hold_cons (u : Tape a b k) (i x v) (c : Clause a b k) :
    Holds u ((i,x,v)::c) ↔ u i x = v ∧ Holds u c := by
  simp [Holds]

private lemma pull_ok (e : Rule a b k q) (u : Tape a b k) (c : Clause a b k) :
    (∃ d, pull e c = some d ∧ Holds u d) ↔ Holds (step e u) c := by
  induction c with
  | nil => simp [pull, Holds]
  | cons z c ih =>
    obtain ⟨i,x,v⟩ := z
    rw [hold_cons, ← ih]
    by_cases h : shift e i x = 0
    · by_cases hv : e.writeSym i = v <;> simp [pull, step, h, hv]
    · cases he : pull e c <;> simp [pull, step, h, he, hold_cons]

private lemma reads_ok (e : Rule a b k q) (u : Tape a b k) (c : Clause a b k) :
    Holds u (reads e ++ c) ↔ (∀ i, u i 0 = e.readSym i) ∧ Holds u c := by
  simp [Holds, reads, or_imp, forall_and]

private lemma base_ok (D : Table a b k q) (u : Tape a b k) (s) :
    (∃ c ∈ base D s, Holds u c) ↔ s ∈ D.finals := by
  unfold base
  split <;> simp_all [Holds]

private lemma layer_ok (D : Table a b k q) (t) (s) (u : Tape a b k) :
    (∃ c ∈ layer D t s, Holds u c) ↔ accepts D t s u := by
  induction t generalizing s u with
  | zero => exact base_ok D u s
  | succ t ih =>
    rw [layer, accepts]
    simp only [List.mem_append, or_and_right, exists_or, base_ok]
    apply or_congr_right
    constructor
    · rintro ⟨c,hc,h⟩
      obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hc
      split at hm
      · rename_i hs
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
        obtain ⟨w,hw,hw'⟩ := List.mem_filterMap.mp hd
        obtain ⟨hr,hh⟩ := (reads_ok e u d).mp h
        exact ⟨e,he,hs,hr,(ih _ _).mp ⟨w,hw,(pull_ok e u w).mp ⟨d,hw',hh⟩⟩⟩
      · simp at hm
    · rintro ⟨e,he,hs,hr,h⟩
      obtain ⟨w,hw,hw'⟩ := (ih _ _).mpr h
      obtain ⟨d,hd,hh⟩ := (pull_ok e u w).mpr hw'
      refine ⟨_, List.mem_flatMap.mpr ⟨e,he,?_⟩, (reads_ok e u d).mpr ⟨hr,hh⟩⟩
      rw [if_pos hs]
      exact List.mem_map.mpr ⟨d, List.mem_filterMap.mpr ⟨w,hw,hd⟩,rfl⟩

private lemma test_ok (D : Table a b k q) (w) (t) :
    test D t w = true ↔ byTime D w t := by
  simpa [test,Holds,byTime] using layer_ok D t 0 (initial w)

private lemma words_ok (w : List (Fin a)) (n : ℕ) :
    w ∈ words a n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w <;> simp [words, ih]

private lemma mono (D : Table a b k q) (s) (u : Tape a b k) {t j : ℕ}
    (le : t ≤ j) (h : accepts D t s u) : accepts D j s u := by
  induction t generalizing j s u with
  | zero => cases j <;> simp_all [accepts]
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [accepts] at h ⊢
      rcases h with hf|⟨e,he,hs,hr,r⟩
      · exact Or.inl hf
      exact Or.inr ⟨e,he,hs,hr,ih _ _ (by omega : t ≤ j) r⟩

private lemma locality (D : Table a b k q) (t : ℕ) (s) (u v : Tape a b k)
    (same : ∀ i x, -(t : ℤ) < x → x < t → u i x = v i x)
    (h : accepts D t s u) : accepts D t s v := by
  induction t generalizing s u v with
  | zero => exact h
  | succ t ih =>
    rw [accepts] at h ⊢
    rcases h with hf | ⟨e,he,hs,hr,run⟩
    · exact .inl hf
    refine .inr ⟨e,he,hs,fun i => (same i 0 (by omega) (by omega)).symm.trans (hr i),
      ih _ _ _ ?_ run⟩
    intro i x hl hu
    unfold step
    split
    · rfl
    · have := (e.dir i).isLt
      apply same <;> unfold shift <;> omega

private lemma trim (D : Table a b k q) (w : List (Fin a)) {t j : ℕ} (le : t ≤ j) :
    byTime D (w.take j) t ↔ byTime D w t := by
  have h : ∀ i x, -(t:ℤ) < x → x < t →
      initial (k:=k) (b:=b) (w.take j) i x = initial w i x := by
    intro i x _ hu
    unfold initial
    split
    · rw [List.getElem?_take_of_lt (by omega : x.toNat < j)]
    · rfl
  exact ⟨locality D t 0 _ _ h,locality D t 0 _ _ (fun i x l r => (h i x l r).symm)⟩

private lemma fresh_ok (D : Table a b k q) (n t : ℕ) :
    fresh D n t = true ↔ ∃ w : List (Fin a), w.length ≤ n ∧ byTime D w (t+1) ∧ ¬byTime D w t := by
  have neg (x : Bool) : (!x) = true ↔ ¬ x = true := by cases x <;> decide
  simp only [fresh,List.any_eq_true,words_ok,Bool.and_eq_true,neg, test_ok]
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w, le_trans hw (min_le_left _ _),h⟩
  · rintro ⟨w,hw,h,hn⟩
    refine ⟨w.take (t+1), ?_, (trim D w le_rfl).mpr h,
      fun r => hn ((trim D w (Nat.le_succ t)).mp r)⟩
    rw [List.length_take]
    omega

private def stamps (D : Table a b k q) (n : ℕ) : Set ℕ :=
  insert 0 {r : ℕ | ∃ t, r = t+1 ∧ fresh D n t = true}

private lemma stampBound (D : Table a b k q) (n t : ℕ) :
    bound D n t ↔ ∀ r ∈ stamps D n, r ≤ t := by
  constructor
  · intro h r hr
    rcases hr with h0|⟨i,rfl,hi⟩
    · exact h0.symm ▸ Nat.zero_le t
    obtain ⟨w,hw,yes,no⟩ := (fresh_ok D n i).mp hi
    by_contra! small
    exact no (mono D _ _ (by omega : t ≤ i) (h w hw ⟨_,yes⟩))
  · rintro h w hw ⟨j,hj⟩
    induction j with
    | zero => exact mono D _ _ (Nat.zero_le t) hj
    | succ j ih =>
      by_cases le : j+1 ≤ t
      · exact mono D _ _ le hj
      apply ih
      by_contra bad
      exact le (h (j+1) (Or.inr ⟨j,rfl,(fresh_ok D n j).mpr ⟨w,hw,hj,bad⟩⟩))

private lemma same (D : Table a b k q) (T : ℕ → ℕ) : profile D T ↔ records D T := by
  constructor
  · intro h n hn
    have lo := h n hn
    have upper := (stampBound D n (T n)).mp lo.1
    change IsGreatest (stamps D n) (T n)
    refine ⟨?_,fun r hr => upper r hr⟩
    by_contra bad
    have pos : 0 < T n := Nat.pos_of_ne_zero (fun e => bad (Or.inl e))
    have hm : bound D n (T n - 1) := by
      apply (stampBound D n _).mpr
      intro r hr
      have he : r ≠ T n := fun eq => bad (eq ▸ hr)
      have := upper r hr
      omega
    have hh : T n ≤ T n - 1 := lo.2 hm
    omega
  · intro h n hn
    have hi : IsGreatest (stamps D n) (T n) := h n hn
    exact ⟨(stampBound D n _).mpr fun _ hr => hi.2 hr,
      fun j hj => (stampBound D n j).mp hj _ hi.1⟩

private lemma finiteBound (D : Table a b k q) (L : List (List (Fin a))) :
    ∃ t : ℕ, ∀ w ∈ L, (∃ j, byTime D w j) → byTime D w t := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons v l ih =>
    obtain ⟨t,ht⟩ := ih
    by_cases h : ∃ j, byTime D v j
    · obtain ⟨j,hj⟩ := h
      refine ⟨max j t, ?_⟩
      intro w hw ha
      rcases List.mem_cons.mp hw with rfl|hw
      · exact mono D _ _ (le_max_left _ _) hj
      · exact mono D _ _ (le_max_right _ _) (ht w hw ha)
    · refine ⟨t, ?_⟩
      intro w hw ha
      rcases List.mem_cons.mp hw with rfl|hw
      · exact (h ha).elim
      · exact ht w hw ha

private lemma existsProfile (D : Table a b k q) : ∃ T, profile D T := by
  classical
  have ex (n : ℕ) : ∃ t, bound D n t := by
    obtain ⟨t,h⟩ := finiteBound D (words a n)
    exact ⟨t, fun w hw => h w ((words_ok w n).mpr hw)⟩
  exact ⟨fun n => Nat.find (ex n), fun n _ =>
    ⟨Nat.find_spec (ex n), fun _ ht => Nat.find_min' (ex n) ht⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_307288.main := by
  refine ⟨fun _ _ _ _ D => existsProfile D, ?_⟩
  intro T
  constructor
  · constructor
    · rintro ⟨a,b,k,q,D,h⟩
      exact ⟨a,b,k,q,D,(same D T).mp h⟩
    · rintro ⟨a,b,k,q,D,h⟩
      exact ⟨a,b,k,q,D,(same D T).mpr h⟩
  intro a b k q D h
  refine ⟨?_,?_,?_⟩
  · intro n hn jump
    by_contra! small
    have hb : bound D (n+1) (T n) := by
      rintro w hw ⟨j,hj⟩
      have run := (h (n+1) (by omega)).1 w hw ⟨j,hj⟩
      have cut := (trim D w (by omega : T (n+1) ≤ n)).mpr run
      have len : (w.take n).length ≤ n := by rw [List.length_take]; omega
      exact (trim D w (by omega : T n ≤ n)).mp ((h n hn).1 _ len ⟨_,cut⟩)
    have := (h (n+1) (by omega)).2 (show T n ∈ {t | bound D (n+1) t} from hb)
    omega
  · intro w
    rw [test_ok]
    exact ⟨(h _ (le_max_left 1 w.length)).1 w (le_max_right _ _),fun hw => ⟨_,hw⟩⟩
  · intro n t hn
    constructor
    · intro le w hw ha
      exact (test_ok D w t).mpr (mono D _ _ le ((h n hn).1 w ((words_ok w n).mp hw) ha))
    · intro he
      apply (h n hn).2
      intro w hw ha
      exact (test_ok D w t).mp (he w ((words_ok w n).mpr hw) ha)
