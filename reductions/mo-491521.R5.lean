import OMAStatements.S_mo_491521

/-!
Delete an adjacent equal pair in a center. Compare the volume above the
cutoff with those after deleting one bit and after deleting both bits.
The first remaining diagonal and the smaller cutoffs have different
constant-center residuals. H3 records the boundary cases needed by the
length induction. The cutoff near twice the radius and the alternating
case follow the argument of @Ho2ru in the public problem brief.
-/
namespace OMA.R_mo_491521_R5

open Finset OMA.S_mo_491521

def H1 : Prop :=
  let F (n k d : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d ∧ k < jumps x)).card
  ∀ (n d : ℕ), 3 ≤ d → 2*d+2 < n → ∀ y : Fin n → Fin 2,
    (∃ i j : Fin n, j.val = i.val+1 ∧ y i=y j) →
    ∃ i j : Fin n, j.val = i.val+1 ∧ y i = y j ∧
    ∃ u : Fin (n-1) → Fin 2, ∃ v : Fin (n-2) → Fin 2,
      (∀ a : Fin (n-1), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 1) ∧ u a = y b) ∧
      (∀ a : Fin (n-2), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 2) ∧ v a = y b) ∧
      F (n-1) (2*d-3) d u + F (n-2) (2*(d-1)-3) (d-1) v + F n (2*d-3) d (fun _ => 1) ≤
        F n (2*d-3) d y + F (n-1) (2*d-3) d (fun _ => 1) +
          F (n-2) (2*(d-1)-3) (d-1) (fun _ => 1)

def H2 : Prop :=
  let F (n k d : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d ∧ k < jumps x)).card
  ∀ (n k d : ℕ), 2 ≤ k → k+4 ≤ 2*d → 2*d+1 < n → ∀ y : Fin n → Fin 2,
    (∃ i j : Fin n, j.val = i.val+1 ∧ y i=y j) →
    ∃ i j : Fin n, j.val = i.val+1 ∧ y i = y j ∧
    ∃ u : Fin (n-1) → Fin 2, ∃ v : Fin (n-2) → Fin 2,
      (∀ a : Fin (n-1), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 1) ∧ u a = y b) ∧
      (∀ a : Fin (n-2), ∃ b : Fin n,
        b.val = a.val + (if a.val < i.val then 0 else 2) ∧ v a = y b) ∧
      F (n-1) k d u + F (n-2) (k-2) (d-1) v + F n k d (fun _ => 1) ≤
        F n k d y + F (n-1) k d (fun _ => 1) + F (n-2) (k-2) (d-1) (fun _ => 1)

def H3 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d < n →
    (k ≤ 1 ∨ 2*d ≤ k+2 ∨ n=2*d+1 ∨ (n=2*d+2 ∧ k=2*d-3) ∨
      ¬ (∃ i j : Fin n, j.val = i.val+1 ∧ y i=y j)) →
    volume n k d y ≤ volume n k d (fun _ => 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_491521.main := by
  intro diagonal lower boundary
  let B (n d : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d)).card
  let F (n k d : ℕ) (y : Fin n → Fin 2) :=
    (univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d ∧ k < jumps x)).card
  have hB (n d : ℕ) (y : Fin n → Fin 2) : B n d y = B n d (fun _=>1) := by
    let s (i : Fin n) := 1-y i
    let E : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
      ⟨fun x i => x i+s i, fun x i => x i-s i,
       fun x => by funext i; simp,fun x => by funext i; simp⟩
    have hE : E y=(fun _=>1) := by
      funext i
      change y i+(1-y i)=1
      abel
    have hD (x : Fin n → Fin 2) : hammingDist (E x) (E y)=hammingDist x y :=
      hammingDist_comp (fun i a => a+s i) (fun _ _ _ h => add_right_cancel h)
    apply card_equiv E
    intro x
    simp only [mem_filter,mem_univ,true_and,←hE,hD]
  have hsum (n k d : ℕ) (y : Fin n → Fin 2) : volume n k d y+F n k d y=B n d y := by
    let A := univ.filter (fun x : Fin n → Fin 2 => hammingDist x y≤d)
    have h := card_filter_add_card_filter_not (s:=A) (fun x => jumps x≤k)
    simpa [A,B,F,volume,filter_filter,not_le,and_comm] using h
  have hiff (n k d : ℕ) (y : Fin n → Fin 2) :
      volume n k d y ≤ volume n k d (fun _=>1) ↔ F n k d (fun _=>1) ≤ F n k d y := by
    have ha := hsum n k d y
    have hb := hsum n k d (fun _=>1)
    rw [hB] at ha
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k d y hk hd
    by_cases hb : k ≤ 1 ∨ 2*d ≤ k+2 ∨ n=2*d+1 ∨ (n=2*d+2 ∧ k=2*d-3) ∨
        ¬ (∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j)
    · exact boundary n k d y hk hd hb
    have hf : ∃ i j : Fin n, j.val=i.val+1 ∧ y i=y j := by tauto
    have hs1 : ¬ k ≤ 1 := fun h => hb (Or.inl h)
    have hs2 : ¬ 2*d ≤ k+2 := fun h => hb (Or.inr (Or.inl h))
    have hn : n ≠ 2*d+1 := fun h => hb (Or.inr (Or.inr (Or.inl h)))
    have hstep : ∃ u : Fin (n-1) → Fin 2, ∃ v : Fin (n-2) → Fin 2,
        F (n-1) k d u + F (n-2) (k-2) (d-1) v + F n k d (fun _=>1) ≤
          F n k d y + F (n-1) k d (fun _=>1) + F (n-2) (k-2) (d-1) (fun _=>1) := by
      by_cases hdiag : k=2*d-3
      · have he : n ≠ 2*d+2 := fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hdiag⟩))))
        obtain ⟨_,_,_,_,u,v,_,_,h⟩ := diagonal n d (by omega) (by omega) y hf
        refine ⟨u,v,?_⟩
        rwa [hdiag,show (2*d-3)-2=2*(d-1)-3 by omega]
      · obtain ⟨_,_,_,_,u,v,_,_,h⟩ := lower n k d (by omega) (by omega) (by omega) y hf
        exact ⟨u,v,h⟩
    obtain ⟨u,v,h⟩ := hstep
    have hU := (hiff _ _ _ u).mp (ih (n-1) (by omega) k d u (by omega) (by omega))
    have hV := (hiff _ _ _ v).mp (ih (n-2) (by omega) (k-2) (d-1) v (by omega) (by omega))
    exact (hiff _ _ _ y).mpr (by omega)

end OMA.R_mo_491521_R5
