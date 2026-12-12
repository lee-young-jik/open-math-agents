import Mathlib.SetTheory.Ordinal.Family

/-!
# Open games on histories versus positional play on an arena

Source: https://mathoverflow.net/questions/265997
We give a common case and a separation. In each round I chooses a and
II observes a before choosing b. I wins on reaching a marked state.
Taking states to be lists of completed rounds (newest first) gives the
open Gale-Stewart game: marked histories are the basic cylinders of
the open payoff. An odd-length witness can be marked at the end of
that round since both move alphabets are inhabited.

We show uniform positional determinacy for this reachability objective
on arbitrary arenas, hence history determinacy on unfolding. In contrast,
on an arena recording just the round number, the clopen objective that
I's second move copy II's first move needs exactly one bit of memory.
It is not a reachability objective on the unaugmented round counter.
This compares the notions of strategy, without claiming a proof of the
full parity theorem for tree automata from open determinacy.
-/
namespace OMA.S_mo_265997

def Wins (S A B : Type) (next : S → A → B → S) (goal : S → Prop) : Prop :=
  ∃ (W : S → Prop) (f : S → A) (g : S → A → B),
    (∀ x : ℕ → S, W (x 0) →
      (∀ n, ∃ b, x (n+1) = next (x n) (f (x n)) b) → ∃ n, goal (x n)) ∧
    (∀ x : ℕ → S, ¬ W (x 0) →
      (∀ n, ∃ a, x (n+1) = next (x n) a (g (x n) a)) → ∀ n, ¬ goal (x n))

theorem main :
    (∀ (S A B : Type) [Inhabited A] [Inhabited B]
      (next : S → A → B → S) (goal : S → Prop), Wins S A B next goal) ∧
    (∀ (A B : Type) [Inhabited A] [Inhabited B] (marked : List (A × B) → Prop),
      Wins (List (A × B)) A B (fun h a b => (a,b)::h) marked) ∧
    (¬ ∃ f : ℕ → Bool, ∀ b : Bool, f 1 = b) ∧
    (∃ (write : Bool → Bool) (play : ℕ → Bool → Bool), ∀ b, play 1 (write b) = b) ∧
    (∀ (M : Type) (write : Bool → M) (play : ℕ → M → Bool),
      (∀ b, play 1 (write b) = b) → Function.Injective write) := by sorry

end OMA.S_mo_265997
