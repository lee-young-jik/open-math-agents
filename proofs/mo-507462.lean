import OMAStatements.S_mo_507462
import Mathlib.Tactic.Ring

open OMA.S_mo_507462

private lemma transfer (l : List Row) (S : Set Pt)
    (same : ∀ p, p ∈ S ↔ available l p) (r : Row) (p : Pt) :
    p ∈ S ∪ cross r.1 ↔ available (r::l) p := by
  rw [Set.mem_union, same, available, or_comm]
  rfl

private lemma seed_ok (p : Pt) : p ∈ seed ↔ available [] p := by
  simp [seed,available]

private lemma encode {j S} (h : Draw j S) :
    ∃ l : List Row, l.length = j ∧ checkRows l ∧ ∀ p, p ∈ S ↔ available l p := by
  induction h with
  | start => exact ⟨[],rfl,True.intro,seed_ok⟩
  | add past h ok old meet ih =>
    obtain ⟨l,hl,hc,hs⟩ := ih
    obtain ⟨w,hw⟩ := meet
    obtain ⟨a,b,c,d⟩ := old
    refine ⟨(h,w)::l, ?_, ?_, transfer l _ hs (h,w)⟩
    · simp [hl]
    · exact ⟨hc,ok,hw.1,hw.2,(hs _).mp a,(hs _).mp b,(hs _).mp c,(hs _).mp d⟩

private lemma decode (l : List Row) (ok : checkRows l) :
    ∃ S, Draw l.length S ∧ ∀ p, p ∈ S ↔ available l p := by
  induction l with
  | nil => exact ⟨seed,.start,seed_ok⟩
  | cons r l ih =>
    rw [checkRows] at ok
    obtain ⟨hc,h,u,v,a,b,c,d⟩ := ok
    obtain ⟨S,hd,hs⟩ := ih hc
    have old : anchors S r.1 :=
      ⟨(hs _).mpr a,(hs _).mpr b,(hs _).mpr c,(hs _).mpr d⟩
    exact ⟨_,.add hd r.1 h old ⟨r.2,u,v⟩,transfer l S hs r⟩

private lemma exactRows (p : Pt) (j : ℕ) :
    makes p j ↔ ∃ l : List Row, l.length = j ∧ checkRows l ∧ available l p := by
  constructor
  · rintro ⟨S,hd,hp⟩
    obtain ⟨l,len,ok,hs⟩ := encode hd
    exact ⟨l,len,ok,(hs p).mp hp⟩
  · rintro ⟨l,rfl,ok,hp⟩
    obtain ⟨S,hd,hs⟩ := decode l ok
    exact ⟨S,hd,(hs p).mpr hp⟩

theorem OMA.solution : type_of% @OMA.S_mo_507462.main := by
  refine ⟨exactRows,?_,?_⟩
  · intro l
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [work,List.length_cons]
      calc
        _ = work l + l.length + 4*l.length + 2 := by omega
        _ = _ := by rw [ih]; ring
  · intro f lo hi x L k unique given
    constructor
    · rintro ⟨j,hj,make⟩
      have short : ∃ i < min k (L+1), makes (x,0) i := by
        by_cases h : j ≤ L
        · exact ⟨j,by omega,make⟩
        · exact ⟨L,by omega,given⟩
      obtain ⟨i,hi',m⟩ := short
      obtain ⟨l,hl,hc,hp⟩ := (exactRows _ _).mp m
      exact ⟨l,x,by omega,(unique x).mpr rfl,hc,hp⟩
    · rintro ⟨l,y,h,ht,hc,hp⟩
      rw [(unique y).mp ht] at hp
      exact ⟨l.length,by omega,(exactRows _ _).mpr ⟨l,rfl,hc,hp⟩⟩
