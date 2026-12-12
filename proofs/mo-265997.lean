import OMAStatements.S_mo_265997

namespace OMA.P_mo_265997
open OMA.S_mo_265997
noncomputable section
variable {S : Type} (E : S → S → Prop) (owner : S → Bool) (base : Bool)

lemma cons (q : S → Prop) (b : Bool) (x : ℕ → S) (ps : List ((S → Prop) × Bool)) :
    outcome base x ((q,b)::ps) = @ite Bool (Often q x) (Classical.propDecidable _) b
      (outcome base x ps) := by
  classical
  rfl

lemma shift (x : ℕ → S) (k : ℕ) (ps : List ((S → Prop) × Bool)) :
    outcome base (fun n => x (k+n)) ps = outcome base x ps := by
  classical
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    obtain ⟨q,b⟩ := z
    have h : Often q (fun n => x (k+n)) ↔ Often q x := by
      constructor
      · intro o n
        obtain ⟨m,hm,e⟩ := o n
        exact ⟨k+m,by omega,e⟩
      · intro o n
        obtain ⟨m,hm,e⟩ := o (k+n)
        exact ⟨m-k,by omega,by dsimp; rwa [Nat.add_sub_of_le (by omega : k ≤ m)]⟩
    simp only [cons,h,ih]

structure Plan (S : Type) where
  side : S → Bool
  move : S → S

structure Valid (ps : List ((S → Prop) × Bool)) (active : S → Prop)
    (exit : S → Bool) (p : Plan S) : Prop where
  terminal : ∀ s, ¬ active s → p.side s = exit s
  legal : ∀ s, E s (p.move s)
  closed : ∀ s t, active s → follows E owner p.move (p.side s) s t → p.side t = p.side s
  infinite : ∀ (x : ℕ → S) (c : Bool), (∀ n, active (x n)) → (∀ n, p.side (x n) = c) →
    (∀ n, follows E owner p.move c (x n) (x (n+1))) → outcome base x ps = c

def force (d : Bool) (U : S → Prop) (s : S) :=
  if owner s = d then ∃ t, E s t ∧ U t else ∀ t, E s t → U t

lemma pick (serial : ∀ s, ∃ t, E s t) (b : Bool) (U : S → Prop) (s : S) :
    ∃ t, E s t ∧ ∀ v, E s v →
      (force E owner (!b) U s → (owner s = (!b) → v = t) → U v) ∧
      (¬ force E owner (!b) U s → (owner s = b → v = t) → ¬ U v) := by
  classical
  obtain ⟨w,hw⟩ := serial s
  by_cases e : owner s = (!b)
  · simp only [force,if_pos e]
    by_cases h : ∃ t, E s t ∧ U t
    · obtain ⟨t,ht,u⟩ := h
      exact ⟨t,ht,fun v _ => ⟨fun _ a => (a e).symm ▸ u,fun no => (no ⟨t,ht,u⟩).elim⟩⟩
    · exact ⟨w,hw,fun v hv => ⟨fun j => (h j).elim,fun _ _ u => h ⟨v,hv,u⟩⟩⟩
  · simp only [force,if_neg e]
    by_cases h : ∀ t, E s t → U t
    · exact ⟨w,hw,fun v hv => ⟨fun _ _ => h v hv,fun no => (no h).elim⟩⟩
    · push Not at h
      obtain ⟨t,ht,u⟩ := h
      exact ⟨t,ht,fun v hv => ⟨fun f _ => f v hv,fun _ a => (a (Bool.not_eq_not.mp e)).symm ▸ u⟩⟩

/-- At a leading priority, cut the play and use a one-step test for
entry into an earlier region of the player disfavored by that priority. -/
def stages (b : Bool) (F : (S → Prop) → Plan S) : Ordinal.{0} → Plan S :=
  Ordinal.lt_wf.fix (C := fun _ => Plan S)
    (fun i prev => F (fun s => ∃ j, ∃ h : j < i, (prev j h).side s ≠ b))

def prior (b : Bool) (Y : Ordinal.{0} → Plan S) (i : Ordinal.{0}) (s : S) :=
  ∃ j < i, (Y j).side s ≠ b

lemma recEq (b : Bool) (F : (S → Prop) → Plan S) (i : Ordinal.{0}) :
    stages b F i = F (prior b (stages b F) i) := by
  unfold stages
  rw [WellFounded.fix_eq]
  unfold prior
  simp

/-- Earliest membership if it exists. The single fallback index
dominates all earliest indices, even on an infinite arena. -/
lemma indices (b : Bool) (Y : Ordinal.{0} → Plan S) :
    ∃ r : S → Ordinal.{0},
      (∀ i s, (Y i).side s ≠ b → (Y (r s)).side s ≠ b ∧ r s ≤ i) ∧
      (∀ s t, (Y (r s)).side s = b → ¬ prior b Y (r s) t →
        (Y (r t)).side t = b ∧ r t = r s) := by
  classical
  let A := fun s => {i | (Y i).side s ≠ b}
  let first := fun s => if h : (A s).Nonempty then Ordinal.lt_wf.min (A s) h else 0
  let top := ⨆ s, first s + 1
  let r := fun s => if (A s).Nonempty then first s else top
  have good (s) (h : (A s).Nonempty) : (Y (r s)).side s ≠ b := by
    dsimp [r,first]
    rw [if_pos h,dif_pos h]
    exact Ordinal.lt_wf.min_mem _ h
  refine ⟨r,?_,?_⟩
  · intro i s e
    have h : (A s).Nonempty := ⟨i,e⟩
    refine ⟨good s h,?_⟩
    dsimp [r,first]
    rw [if_pos h,dif_pos h]
    exact Ordinal.lt_wf.min_le (s := A s) e
  · intro s t hs no
    have ns : ¬ (A s).Nonempty := fun h => good s h hs
    have rs : r s = top := if_neg ns
    have nt : ¬ (A t).Nonempty := by
      intro h
      apply no
      exact ⟨r t,by rw [rs,show r t = first t from if_pos h]; exact Ordinal.lt_iSup_add_one first t,
        good t h⟩
    exact ⟨by by_contra e; exact nt ⟨_,e⟩, (show r t = top from if_neg nt).trans rs.symm⟩

lemma stable (f : ℕ → Ordinal.{0}) (h : ∀ i, f (i+1) ≤ f i) :
    ∃ k, ∀ n, f (k+n) = f k := by
  have ne : (Set.range f).Nonempty := ⟨_,0,rfl⟩
  obtain ⟨k,e⟩ := Ordinal.lt_wf.min_mem _ ne
  refine ⟨k,fun n => le_antisymm ?_ ?_⟩
  · induction n with
    | zero => exact le_rfl
    | succ n ih => exact (h _).trans ih
  · exact e.symm ▸ (Ordinal.lt_wf.min_le (s := Set.range f)
      (show f (k+n) ∈ Set.range f from ⟨_,rfl⟩))

lemma extend (serial : ∀ s, ∃ t, E s t) (ps : List ((S → Prop) × Bool))
    (active : S → Prop) (exit : S → Bool) (q : S → Prop) (b : Bool)
    (ih : ∀ (A : S → Prop) (Z : S → Bool), (∀ s, A s → ¬ q s) →
      ∃ p, Valid E owner base ps A Z p) :
    ∃ p, Valid E owner base ((q,b)::ps) active exit p := by
    classical
    let live := fun (P : S → Prop) s => active s ∧ ¬ q s ∧ ¬ P s
    let pay := fun (U : S → Prop) s =>
      if U s then !b else if active s then (if force E owner (!b) U s then !b else b) else exit s
    choose F hf using fun U => ih (live U) (pay U) (fun _ h => h.2.1)
    let Y := stages b F
    let U := prior b Y
    have hv (i) : Valid E owner base ps (live (U i)) (pay (U i)) (Y i) := by
      change Valid E owner base ps (live (prior b (stages b F) i)) (pay (prior b (stages b F) i)) (stages b F i)
      rw [recEq]
      exact hf _
    obtain ⟨r,early,late⟩ := indices b Y
    choose g hg using fun s => pick E owner serial b (U (r s)) s
    let C := fun s => (Y (r s)).side s
    let M := fun s => if q s then g s else (Y (r s)).move s
    have fresh (s) : ¬ U (r s) s := by
      rintro ⟨i,lt,h⟩
      exact lt.not_ge (early _ _ h).2
    have term (s) (a : ¬ active s) : C s = exit s := by
      unfold C
      rw [(hv _).terminal s (fun h => a h.1)]
      simp [pay,a,fresh]
    have legal (s) : E s (M s) := by
      unfold M
      split
      · exact (hg s).1
      · exact (hv _).legal s
    have step (s t) (ha : active s) (h : follows E owner M (C s) s t) :
        C t = C s ∧ r t ≤ r s ∧ (q s → C s ≠ b → r t < r s) := by
      by_cases p : q s
      · have e : C s = if force E owner (!b) (U (r s)) s then !b else b := by
          unfold C
          rw [(hv _).terminal s (fun k => k.2.1 p)]
          simp [pay,ha,fresh]
        have z := (hg s).2 t h.1
        split at e
        · rename_i yes
          obtain ⟨j,jlt,d⟩ := z.1 yes (by rw [← e];simpa [M,p] using h.2)
          obtain ⟨k,l⟩ := early j t d
          exact ⟨(Bool.eq_not_of_ne k).trans e.symm,l.trans jlt.le,fun _ _ => l.trans_lt jlt⟩
        · rename_i no
          have k := late s t e (z.2 no (by rw [← e];simpa [M,p] using h.2))
          exact ⟨k.1.trans e.symm,k.2.le,fun _ n => (n e).elim⟩
      · have e : (Y (r s)).side t = C s :=
          (hv _).closed s t ⟨ha,p,fresh s⟩ ⟨h.1,by simpa [M,p,C] using h.2⟩
        by_cases j : C s = b
        · have no : ¬ U (r s) t := by
            intro old
            have cut := (hv (r s)).terminal t (fun a => a.2.2 old)
            rw [e,j] at cut
            simp [pay,old] at cut
          have k := late s t j no
          exact ⟨k.1.trans j.symm,k.2.le,fun a => (p a).elim⟩
        · have k := early (r s) t (fun h => j (e.symm.trans h))
          exact ⟨(Bool.eq_not_of_ne k.1).trans (Bool.eq_not_of_ne j).symm,
            k.2,fun a => (p a).elim⟩
    refine ⟨⟨C,M⟩,term,legal,fun s t a e => (step s t a e).1,?_⟩
    intro x c ha hc hm
    change ∀ n, C (x n) = c at hc
    have along (n : ℕ) := step (x n) (x (n+1)) (ha n) (by rw [hc];exact hm n)
    obtain ⟨k,fix⟩ := stable (fun n => r (x n)) (fun n => (along n).2.1)
    change ∀ n, r (x (k+n)) = r (x k) at fix
    rw [cons]
    split
    · rename_i often
      by_contra ne
      obtain ⟨m,ge,hq⟩ := often k
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ge
      have lt := (along (k+n)).2.2 hq (by rw [hc]; exact Ne.symm ne)
      exact lt.ne ((fix (n+1)).trans (fix n).symm)
    · rename_i rare
      unfold Often at rare
      push Not at rare
      obtain ⟨l,hl⟩ := rare
      let j := k+l
      have idx (n) : r (x (j+n)) = r (x k) := by unfold j; rw [Nat.add_assoc]; exact fix _
      have skip (n) : ¬ q (x (j+n)) := hl _ (by unfold j; omega)
      rw [← shift base x j ps]
      apply (hv (r (x k))).infinite
      · intro n
        exact ⟨ha _,skip n,by rw [← idx n]; exact fresh _⟩
      · intro n
        rw [← idx n]
        exact hc _
      · intro n
        refine ⟨(hm (j+n)).1,?_⟩
        intro own
        have z := (hm (j+n)).2 own
        change x (j+n+1) = M (x (j+n)) at z
        rw [show M (x (j+n)) = _ from if_neg (skip n),idx n] at z
        exact z

theorem build (serial : ∀ s, ∃ t, E s t) (ps : List ((S → Prop) × Bool))
    (active : S → Prop) (exit : S → Bool) :
    ∃ p, Valid E owner base ps active exit p := by
  induction ps generalizing active exit with
  | cons z ps ih =>
    exact extend E owner base serial ps active exit z.1 z.2 (fun A Z _ => ih A Z)
  | nil =>
    have ser := serial
    choose m hm using ser
    have terminal (A : S → Prop) (Z : S → Bool) (h : ∀ s, A s → ¬ True) :
        ∃ p, Valid E owner base [] A Z p :=
      ⟨⟨Z,m⟩,fun _ _ => rfl,hm,fun s _ a _ => (h s a trivial).elim,
        fun x _ ha _ _ => (h _ (ha 0) trivial).elim⟩
    obtain ⟨p,h⟩ := extend E owner base serial [] active exit (fun _ => True) base terminal
    refine ⟨p,h.terminal,h.legal,h.closed,?_⟩
    intro x c ha hc hm
    have win := h.infinite x c ha hc hm
    rw [cons] at win
    split at win <;> exact win

lemma stays (ps : List ((S → Prop) × Bool)) (A : S → Prop) (Z : S → Bool) (p : Plan S)
    (h : Valid E owner base ps A Z p) (x : ℕ → S) (ha : ∀ n, A (x n))
    (hm : ∀ n, follows E owner p.move (p.side (x 0)) (x n) (x (n+1))) :
    outcome base x ps = p.side (x 0) := by
  apply h.infinite x _ ha _ hm
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (h.closed _ _ (ha n) (by rw [ih]; exact hm n)).trans ih

lemma chainParity (ps : List ((S → Prop) × (S → Prop))) (h : Chain ps) (x : ℕ → S) :
    Rabin ps x ↔ outcome false x (priorities ps) = true := by
  classical
  induction ps with
  | nil => simp [Rabin,priorities,outcome]
  | cons p ps ih =>
    obtain ⟨e,f⟩ := p
    have splitR : Rabin ((e,f)::ps) x ↔ (¬ Often e x ∧ Often f x) ∨ Rabin ps x := by
      simp [Rabin]
    have w : priorities ((e,f)::ps) = (e,false)::(f,true)::priorities ps := rfl
    rw [splitR,w,cons,cons]
    by_cases r : Often e x
    · have no : ¬ Rabin ps x := by
        rintro ⟨t,ht,k,_⟩
        apply k
        intro n
        obtain ⟨m,hm,a⟩ := r n
        exact ⟨m,hm,h.1 t ht _ a⟩
      simp [r,no]
    · by_cases s : Often f x <;> simp [r,s,ih h.2]

lemma chainGame (ps : List ((S → Prop) × (S → Prop))) (h : Chain ps) :
    ChainGame E owner ps := by
  classical
  let A := fun s => ∃ t, E s t
  let R := fun s t => E s t ∨ (¬ A s ∧ t = s)
  have sr (s) : ∃ t, R s t := by
    by_cases a : A s
    · obtain ⟨t,ht⟩ := a
      exact ⟨t,Or.inl ht⟩
    · exact ⟨s,Or.inr ⟨a,rfl⟩⟩
  obtain ⟨p,k⟩ := build R owner false sr (priorities ps) A (fun s => !owner s)
  refine ⟨p.side,p.move,fun s a => (k.legal s).resolve_right (fun j => j.1 a),
    k.terminal,?_,?_⟩
  · exact fun s t e => k.closed s t ⟨t,e.1⟩ ⟨Or.inl e.1,e.2⟩
  · intro x hx
    rw [chainParity ps h x,stays R owner false _ _ _ p k x
      (fun n => ⟨_,(hx n).1⟩) (fun n => ⟨Or.inl (hx n).1,(hx n).2⟩)]

lemma sticky (target : S → Prop) (x : ℕ → S) (h : ∀ n, target (x n) → target (x (n+1))) :
    Rabin [(fun _ => False,target)] x ↔ ∃ n, target (x n) := by
  have fail : ¬ Often (fun _ => False) x := by
    intro r
    obtain ⟨_,_,e⟩ := r 0
    exact e
  simp only [Rabin,List.mem_singleton,exists_eq_left,fail,not_false_eq_true,true_and]
  constructor
  · intro a
    obtain ⟨n,_,j⟩ := a 0
    exact ⟨n,j⟩
  · rintro ⟨n,j⟩ m
    exact ⟨max n m,le_max_right _ _,Nat.le_induction (P := fun i _ => target (x i))
      j (fun i _ => h i) _ (le_max_left _ _)⟩

lemma boundary : Ambiguous (Often (fun a : Bool => a = true)) := by
  intro x n
  refine ⟨fun i => if i < n then x i else true,fun i => if i < n then x i else false,
    fun i hi => ⟨if_pos hi,if_pos hi⟩,?_,?_⟩
  · exact fun m => ⟨max m n,le_max_left _ _,if_neg (not_lt.mpr (le_max_right _ _))⟩
  · intro h
    obtain ⟨m,hm,e⟩ := h n
    simp [not_lt.mpr hm] at e

/-- A direct reduction to one Rabin pair on the full history tree.
Positions are stored newest first, so a past prefix is a list suffix. -/
lemma gale (A : Type) [Inhabited A] (mark : List A → Prop) : OpenDetermined A mark := by
  let edge := fun h k : List A => ∃ a, k = a :: h
  let turn := fun h : List A => decide (h.length % 2 = 0)
  let hit := fun h : List A => ∃ l, l <:+ h ∧ mark l
  obtain ⟨side,move,legal,_,_,win⟩ :=
    chainGame edge turn [(fun _ => False,hit)] (by simp [Chain])
  have ok (h) : ∃ a, move h = a :: h :=
    legal h ⟨default::h,default,rfl⟩
  choose play hp using ok
  refine ⟨side [],play,?_⟩
  intro x followsPlay
  have path (n) : follows edge turn move (side (history x 0)) (history x n) (history x (n+1)) := by
    refine ⟨⟨x n,rfl⟩,fun h => ?_⟩
    rw [history,hp,followsPlay n h]
  have persistent (n) : hit (history x n) → hit (history x (n+1)) := by
    rintro ⟨l,e,m⟩
    exact ⟨l,e.trans (List.suffix_cons _ _),m⟩
  have past (n) (l : List A) (e : l <:+ history x n) : ∃ i, l = history x i := by
    induction n with
    | zero => exact ⟨0,List.suffix_nil.mp e⟩
    | succ n ih =>
      rw [history,List.suffix_cons_iff] at e
      exact e.elim (fun h => ⟨n+1,h⟩) ih
  have w := win (history x) path
  rw [sticky hit (history x) persistent] at w
  refine Iff.trans ?_ w
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,_,List.suffix_refl _,h⟩
  · rintro ⟨n,l,e,h⟩
    obtain ⟨i,rfl⟩ := past n l e
    exact ⟨i,h⟩

end

variable {S A B : Type} (next : S → A → B → S) (goal : S → Prop)

inductive Stage : S → Ordinal.{0} → Prop where
  | hit {s} (h : goal s) : Stage s 0
  | step {s} (a : A) (r : B → Ordinal.{0})
      (h : ∀ b, Stage (next s a b) (r b)) : Stage s (⨆ b, r b + 1)

theorem positional [Inhabited A] [Inhabited B] : Wins S A B next goal := by
  classical
  let R := Stage next goal
  let W := fun s => ∃ o, R s o
  let rank := fun s => if h : W s then Ordinal.lt_wf.min {o | R s o} h else 0
  have cert (s) (h : W s) : R s (rank s) := by
    unfold rank
    rw [dif_pos h]
    exact Ordinal.lt_wf.min_mem _ h
  have minimal (s o) (h : R s o) : rank s ≤ o := by
    unfold rank
    rw [dif_pos (show W s from ⟨o,h⟩)]
    exact Ordinal.lt_wf.min_le (s := {i | R s i}) h
  have push (s) : ∃ a, W s → ¬ goal s → ∀ b,
      W (next s a b) ∧ rank (next s a b) < rank s := by
    by_cases w : W s
    · have t := cert s w
      generalize eq : rank s = i at t ⊢
      cases t with
      | hit h => exact ⟨default, fun _ no => (no h).elim⟩
      | step a r h =>
        exact ⟨a,fun _ _ b => ⟨⟨_,h b⟩,(minimal _ _ (h b)).trans_lt
          (Ordinal.lt_iSup_add_one r b)⟩⟩
    · exact ⟨default,fun h => (w h).elim⟩
  have avoid (s a) : ∃ b, ¬ W s → ¬ W (next s a b) := by
    by_cases w : W s
    · exact ⟨default,fun n => (n w).elim⟩
    by_contra none
    have k (b : B) : W (next s a b) := by
      by_contra bad
      exact none ⟨b,fun _ => bad⟩
    exact w ⟨_,Stage.step a (fun b => rank (next s a b)) (fun b => cert _ (k b))⟩
  choose f hf using push
  choose g hg using avoid
  refine ⟨W,f,g,?_,?_⟩
  · intro x start run
    by_contra bad
    have step (n : ℕ) (wn : W (x n)) : W (x (n+1)) ∧ rank (x (n+1)) < rank (x n) := by
      obtain ⟨b,hb⟩ := run n
      rw [hb]
      exact hf _ wn (fun h => bad ⟨n,h⟩) b
    have stays (n : ℕ) : W (x n) := Nat.rec start (fun i hi => (step i hi).1) n
    let U := Set.range (fun n => rank (x n))
    have ne : U.Nonempty := ⟨_,0,rfl⟩
    obtain ⟨n,hn⟩ := Ordinal.lt_wf.min_mem U ne
    exact Ordinal.lt_wf.not_lt_min U ⟨n+1,rfl⟩ (hn ▸ (step n (stays n)).2)
  · intro x start run n
    have stays (i : ℕ) : ¬ W (x i) := by
      induction i with
      | zero => exact start
      | succ j ih =>
        obtain ⟨a,ha⟩ := run j
        rw [ha]
        exact hg _ _ ih
    exact fun h => stays n ⟨_,Stage.hit h⟩

end OMA.P_mo_265997

open OMA.P_mo_265997 in
theorem OMA.solution : type_of% @OMA.S_mo_265997.main := by
  refine ⟨?_,fun _ E owner ps h => chainGame E owner ps h,
    fun _ target x h => sticky target x h,fun A _ => gale A,boundary,
    fun _ _ _ _ _ N G => positional N G, fun _ _ _ _ m => positional _ m, ?_,
    ⟨id,fun _ => id,fun _ => rfl⟩, ?_⟩
  · intro S E owner base ps serial
    obtain ⟨p,h⟩ := build E owner base serial ps (fun _ => True) (fun _ => false)
    exact ⟨p.side,p.move,h.legal,fun x => stays E owner base _ _ _ p h x (fun _ => trivial)⟩
  · rintro ⟨f,h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))
  · intro M write play h
    exact Function.LeftInverse.injective (show Function.LeftInverse (play 1) write from h)
