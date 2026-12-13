import OMAStatements.S_mo_441249

open OMA.S_mo_441249

private theorem fixed : ∀ a : Bool,
    a = true ↔ DiameterLE (fixedInstance a).1 (fixedInstance a).2 := by
  intro a
  cases a
  · simp only [fixedInstance, Bool.false_eq_true, if_false, false_iff]
    intro h
    obtain ⟨l, h0, _, e⟩ := h [1,0] (by
      rw [show List.range 2 = [0,1] by decide]
      exact List.Perm.swap 0 1 [])
    have hl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
    subst l
    exact (by decide : [1,0] ≠ List.range 2) e
  · simp only [fixedInstance, if_true, true_iff]
    intro p hp
    refine ⟨[], le_rfl, by simp, ?_⟩
    rw [show List.range 1 = [0] by decide] at hp ⊢
    exact List.perm_singleton.mp hp

private theorem keep {b : ℕ} (X : List Bits) (q : Bits → Label b) (P : Bits → Prop)
    (h : ∀ p ∈ X, P p ↔ DiameterLE (q p).1.val (q p).2) :
    let Y := prune (X.map fun p => (p,q p))
    Y.length ≤ b ∧ (∀ p ∈ Y, p ∈ X) ∧ ((∃ p ∈ Y, P p) ↔ ∃ p ∈ X, P p) := by
  let A := X.map fun p => (p,q p)
  let T (j : Fin b) := A.filter fun a => a.2.1 == j
  have sub (p : Bits) (hp : p ∈ prune A) : p ∈ X := by
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hp
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hj
    have ht := List.argmax_mem (m := a) (f := fun a : Bits × Label b => a.2.2)
      (l := T j) ha
    obtain ⟨z,hz,ez⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    subst a
    exact hz
  refine ⟨?_, sub, ?_⟩
  · unfold prune
    exact List.length_filterMap_le _ _ |>.trans_eq List.length_finRange
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨p,sub p hp,e⟩
  · rintro ⟨p,hp,e⟩
    let j := (q p).1
    have ha : (p,q p) ∈ T j := by
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p,hp,rfl⟩, by simp [j]⟩
    cases eq : (T j).argmax (fun a => a.2.2) with
    | none =>
      rw [List.argmax_eq_none.mp eq] at ha
      simp at ha
    | some a =>
      have hm : a ∈ (T j).argmax (fun a => a.2.2) := eq
      have hle : (q p).2 ≤ a.2.2 := List.le_of_mem_argmax (f := fun a : Bits × Label b => a.2.2) ha hm
      obtain ⟨mem, same⟩ := List.mem_filter.mp (List.argmax_mem hm)
      obtain ⟨z,hz,ez⟩ := List.mem_map.mp mem
      subst a
      refine ⟨z,List.mem_filterMap.mpr ⟨j,List.mem_finRange j, ?_⟩, (h z hz).mpr ?_⟩
      · exact congrArg (Option.map Prod.fst) eq
      · have hj : (q z).1 = (q p).1 := eq_of_beq same
        rw [hj]
        intro t ht
        obtain ⟨moves, hlen, ho, hs⟩ := (h p hp).mp e t ht
        exact ⟨moves, hlen.trans hle, ho, hs⟩

private theorem children (X : List Bits) (p : Bits) :
    p ∈ extend X ↔ ∃ a ∈ X, ∃ v : Bool, a ++ [v] = p := by
  simp only [extend, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨a,ha,e⟩|⟨a,ha,e⟩)
    · exact ⟨a,ha,false,e⟩
    · exact ⟨a,ha,true,e⟩
  · rintro ⟨a,ha,_ | _,e⟩
    · exact Or.inl ⟨a,ha,e⟩
    · exact Or.inr ⟨a,ha,e⟩

private theorem branch (X : List Bits) (V : Bits → Bool) (d : ℕ) :
    (∃ p ∈ extend X, possible V d p) ↔ ∃ p ∈ X, possible V (d+1) p := by
  constructor
  · rintro ⟨p,hp,w,hw,e⟩
    obtain ⟨a,ha,v,rfl⟩ := (children X p).mp hp
    exact ⟨a,ha,v::w,by simp [hw],by simpa using e⟩
  · rintro ⟨p,hp,_ | ⟨v,w⟩,hw,e⟩
    · simp at hw
    · exact ⟨p ++ [v],(children X _).mpr ⟨p,hp,v,rfl⟩,w,by simpa using hw,by simpa using e⟩

theorem OMA.solution : type_of% @OMA.S_mo_441249.main := by
  refine ⟨fixed, ?_⟩
  intro b D V R h
  have sim (d : ℕ) (X : List Bits) (width : X.length ≤ b)
      (lengths : ∀ p ∈ X, p.length + d = D) :
      (run R d X).2 ≤ 2*b*d ∧ (run R d X).1.length ≤ b ∧
      ((run R d X).1.any V = true ↔ ∃ p ∈ X, possible V d p) := by
    induction d generalizing X with
    | zero => simpa [run, possible] using width
    | succ d ih =>
      have len (p) (hp : p ∈ extend X) : p.length + d = D := by
        obtain ⟨a,ha,v,rfl⟩ := (children X p).mp hp
        have l := lengths a ha
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      let A := (extend X).map fun p => (p,R d p)
      obtain ⟨w, sub, iff⟩ := keep (extend X) (R d) (possible V d) (fun p hp => h d p (len p hp))
      obtain ⟨cost,sz,e⟩ := ih (prune A) w (fun p hp => len p (sub p hp))
      refine ⟨?_,sz,e.trans (iff.trans (branch X V d))⟩
      change A.length + (run R d (prune A)).2 ≤ _
      have count : A.length = X.length + X.length := by simp [A,extend]
      rw [count,mul_add,mul_one]
      omega
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (R 0 []).1.isLt
  simpa [possible] using sim D [[]] (by simp; omega) (by simp)
