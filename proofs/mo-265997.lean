import OMAStatements.S_mo_265997

namespace OMA.P_mo_265997
open OMA.S_mo_265997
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
  refine ⟨fun _ _ _ _ _ N G => positional N G, fun _ _ _ _ m => positional _ m, ?_,
    ⟨id,fun _ => id,fun _ => rfl⟩, ?_⟩
  · rintro ⟨f,h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))
  · intro M write play h
    exact Function.LeftInverse.injective (show Function.LeftInverse (play 1) write from h)
