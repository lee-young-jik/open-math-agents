import OMAStatements.S_mo_357996

open OMA.S_mo_357996

private lemma cost (C : Code) (t i : ℕ) (x y out : Word)
    (h : run C t i x y = some out) : out.length ≤ t := by
  induction t generalizing i x y out with
  | zero => simp [run] at h
  | succ t ih =>
    rw [run] at h
    split at h
    · contradiction
    · injection h with hh
      subst out; simp
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨u,hu,rfl⟩ := h
      exact Nat.succ_le_succ (ih _ _ _ _ hu)
    · split at h <;> exact Nat.le_succ_of_le (ih _ _ _ _ h)
    · split at h <;> exact Nat.le_succ_of_le (ih _ _ _ _ h)

private lemma size (f : Word → Bool) (n : ℕ) : (table f n).length = 2^n := by
  simp only [table, List.length_map]
  induction n with
  | zero => rfl
  | succ n ih => simp [inputs, ih, Nat.pow_succ, Nat.mul_two]

private lemma wordLen (n) (w : Word) (hw : w ∈ inputs n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [inputs] at hw; simp [hw]
  | succ n ih =>
    simp only [inputs,List.mem_append,List.mem_map] at hw
    rcases hw with ⟨v,h,rfl⟩|⟨v,h,rfl⟩ <;> simp [ih v h]

private lemma lower (P : Program) (n : ℕ) (out : Word) (t : ℕ)
    (h : prints P n out t) : out.length ≤ t := by
  induction P generalizing t with
  | machine C => exact cost C _ _ _ _ _ h
  | enumerate C c k =>
    obtain ⟨g,_,rfl,rfl⟩ := h
    rw [size]
    exact Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by omega))
  | branch j bits other ih =>
    rw [prints] at h
    split at h
    · obtain ⟨rfl,rfl⟩ := h
      omega
    · obtain ⟨s,hs,rfl⟩ := h
      have := ih s hs
      omega

private lemma floorCost (f : Word → Bool) (n t) (h : t ∈ best f n) : 2^n ≤ t := by
  obtain ⟨P,_,hp⟩ := h
  rw [← size f]
  exact lower _ _ _ _ hp

private lemma upper (f : Word → Bool) (P : Program) (hp : correct P f) (n) :
    2^n + n + 2 ∈ best f n := by
  refine ⟨.branch n (table f n) P, ?_, ?_⟩
  · intro j
    by_cases hj : j = n
    · subst j
      exact ⟨_,by rw [prints,if_pos rfl]; exact ⟨rfl,rfl⟩⟩
    obtain ⟨s,hs⟩ := hp j
    exact ⟨n+1+s,by rw [prints,if_neg hj]; exact ⟨s,hs,rfl⟩⟩
  · rw [prints,if_pos rfl,size]
    exact ⟨rfl,by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_357996.main := by
  classical
  constructor
  · rintro f ⟨C,c,k,h⟩
    have hc : correct (.enumerate C c k) f := by
      intro n
      refine ⟨(c*(n+1)^k+n+2)*2^n+1, f, ?_,rfl,rfl⟩
      intro w hw
      simpa only [wordLen n w hw] using h w
    refine ⟨⟨_,hc⟩, ?_⟩
    intro n
    have hu := upper f _ hc n
    have ex : ∃ t, t ∈ best f n := ⟨_,hu⟩
    have least : IsLeast (best f n) (Nat.find ex) :=
      ⟨Nat.find_spec ex,fun _ ht => Nat.find_min' ex ht⟩
    have up := Nat.find_min' ex hu
    have exp : ∀ j : ℕ, j+1 ≤ 2^j := by
      intro j
      induction j with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ]; omega
    have expn := exp n
    have tri : Nat.find ex ≤ 3*2^n := by omega
    refine ⟨_,least,floorCost f n _ least.1,up,tri,?_⟩
    intro M B hb
    have bp : 0 < B n := by
      have hrun := hb (List.replicate n false)
      rw [List.length_replicate] at hrun
      have := cost _ _ _ _ _ _ hrun
      simp only [List.length_cons,List.length_nil] at this; omega
    exact tri.trans (Nat.le_mul_of_pos_right _ bp)
  · let C : Code := [.emit false 1,.stop]
    have hs : solves C (fun _ => false) (fun _ => 2) := by intro w; rfl
    refine ⟨C,fun _ => false,⟨C,2,0,by simpa [solves] using hs⟩,hs,?_⟩
    intro n t ht
    have := floorCost _ _ _ ht
    omega
