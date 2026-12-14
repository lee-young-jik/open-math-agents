import OMAStatements.S_mo_77243
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_77243

private lemma fromInput {d : ℕ} (_hd : 0 < d) (ps : List (ℕ → Bool)) (xs : List ℕ) :
    ∀ x ∈ (splitTable d ps xs).1, x ∈ xs := by
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [splitTable]
    | cons a l =>
      intro x h
      have e := (List.mem_replicate.mp h).2
      exact e ▸ List.mem_cons_self
  | cons p ps ih =>
    intro x h
    rw [splitTable] at h
    rcases List.mem_append.mp h with h|h
    · exact (List.mem_filter.mp (ih _ x h)).1
    · exact (List.mem_filter.mp (ih _ x h)).1

private lemma sizeCost {d : ℕ} (hd : 0 < d) (ps : List (ℕ → Bool)) (xs : List ℕ) :
    let r := splitTable d ps xs
    d*r.1.length ≤ xs.length ∧ xs.length ≤ d*r.1.length + d*2^ps.length ∧
      r.2 = 2*ps.length*xs.length := by
  induction ps generalizing xs with
  | nil =>
    simp only [splitTable, List.length_replicate, List.length_nil, pow_zero, mul_one,
      mul_zero, zero_mul]
    have h := Nat.mod_add_div xs.length d
    have a := Nat.mod_lt xs.length hd
    refine ⟨?_, ?_, True.intro⟩ <;> omega
  | cons p ps ih =>
    have a := ih (xs.filter p)
    have b := ih (xs.filter fun x => !(p x))
    have e := List.length_eq_length_filter_add (l := xs) p
    dsimp only at a b
    simp only [splitTable, List.length_append, List.length_cons, Nat.mul_add, pow_succ]
    refine ⟨by omega, ?_, ?_⟩
    · nlinarith [a.2.1,b.2.1]
    · rw [a.2.2,b.2.2]
      nlinarith [congrArg (fun t => 2*ps.length*t) e]

private lemma splitHits (p q : ℕ → Bool) (xs : List ℕ) :
    hits q xs = hits q (xs.filter p) + hits q (xs.filter fun x => !(p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold hits at *
    cases h : p x <;> cases g : q x <;> simp [h,g,ih] <;> omega

private lemma kept {d : ℕ} (hd : 0 < d) (ps : List (ℕ → Bool)) (xs : List ℕ)
    (q : ℕ → Bool) (hq : q ∈ ps) (b : Bool) :
    d * hits (fun x => q x == b) (splitTable d ps xs).1 ≤ hits (fun x => q x == b) xs := by
  induction ps generalizing xs with
  | nil => simp at hq
  | cons p ps ih =>
    rw [splitTable,splitHits p _ xs]
    simp only [hits, List.filter_append, List.length_append, Nat.mul_add]
    rcases List.mem_cons.mp hq with rfl|h
    · have side (c : Bool) (l : List ℕ) (hc : ∀ x ∈ l, q x = c) :
          d * ((splitTable d ps l).1.filter fun x => q x == b).length ≤
            (l.filter fun x => q x == b).length := by
        have h' : ∀ x ∈ (splitTable d ps l).1, q x = c :=
          fun x hx => hc x (fromInput hd ps l x hx)
        by_cases he : c = b
        · rw [List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr ((h' x hx).trans he)),
            List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr ((hc x hx).trans he))]
          exact (sizeCost hd ps l).1
        · have z : ((splitTable d ps l).1.filter fun x => q x == b) = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro x hx
            obtain ⟨u,w⟩ := List.mem_filter.mp hx
            exact he ((h' x u).symm.trans (beq_iff_eq.mp w))
          simp [z]
      exact Nat.add_le_add (side true _ fun x hx => (List.mem_filter.mp hx).2)
        (side false _ fun x hx => by simpa using (List.mem_filter.mp hx).2)
    · exact Nat.add_le_add (ih _ h) (ih _ h)

private lemma compareHits {d : ℕ} (hd : 0 < d) (ps : List (ℕ → Bool)) (xs : List ℕ)
    (hsize : xs.length = d*d) (q : ℕ → Bool) (hq : q ∈ ps) :
    let l := (splitTable d ps xs).1
    let g := l ++ List.replicate (d-l.length) 0
    d*hits q g ≤ hits q xs + d*2^ps.length ∧ hits q xs ≤ d*hits q g + d*2^ps.length := by
  let l := (splitTable d ps xs).1
  have a : d * hits q l ≤ hits q xs := by simpa [hits,l] using kept hd ps xs q hq true
  have b : d * hits (fun x => !(q x)) l ≤ hits (fun x => !(q x)) xs := by
    simpa [hits,l] using kept hd ps xs q hq false
  have h := sizeCost hd ps xs
  have h1 : d*l.length ≤ d*d := hsize ▸ h.1
  have hl : l.length ≤ d := Nat.le_of_mul_le_mul_left h1 hd
  have h2 : xs.length ≤ d*l.length + d*2^ps.length := h.2.1
  have h3 : d*(d-l.length) ≤ d*2^ps.length := by rw [Nat.mul_sub]; omega
  have hl' := congrArg (fun u => d*u) (List.length_eq_length_filter_add (l := l) q)
  have hx := List.length_eq_length_filter_add (l := xs) q
  have hp := Nat.mul_le_mul_left d (List.length_filter_le q (List.replicate (d-l.length) 0))
  rw [List.length_replicate] at hp
  simp only [hits] at a b
  simp only [Nat.mul_add] at hl'
  change d * hits q (l ++ _) ≤ _ ∧ _ ≤ d * hits q (l ++ _) + _
  simp only [hits, List.filter_append, List.length_append, Nat.mul_add]
  unfold l at *
  constructor <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_77243.main := by
  constructor
  · intro V n w d r
    have hd : 0 < d := by unfold d; positivity
    let xs := List.range (d*d)
    let ps := tests V n w
    let l := (splitTable d ps xs).1
    have h := sizeCost hd ps xs
    have hs : xs.length = d*d := List.length_range
    have ht : ps.length = n/2 := by simp [ps, tests]
    have hl : l.length ≤ d := Nat.le_of_mul_le_mul_left (h.1.trans_eq hs) hd
    refine ⟨?_, ?_, h.2.2.trans (by rw [hs,ht]), ?_⟩
    · change (l ++ List.replicate (d-l.length) 0).length = d
      rw [List.length_append, List.length_replicate]; omega
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact List.mem_range.mp (fromInput hd ps xs x hx)
      · rw [(List.mem_replicate.mp hx).2]
        exact Nat.mul_pos hd hd
    · intro j hj
      have hq : query V n w j ∈ ps := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
      have hh := compareHits hd ps xs hs _ hq
      rw [ht] at hh
      exact hh
  · intro n g hg p
    have H : g.filter p = g := List.filter_eq_self.mpr (fun x hx => decide_eq_true hx)
    refine ⟨by rw [hits,H,hg], ?_⟩
    let l := (List.range (2^n * 2^n)).filter p
    have hn : l.Nodup := List.nodup_range.filter _
    have sub : l.toFinset ⊆ g.toFinset := by
      intro x h
      exact List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2)
    change l.length ≤ _
    rw [← List.toFinset_card_of_nodup hn]
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans_eq hg)
