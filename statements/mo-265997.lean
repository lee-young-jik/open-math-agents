import Mathlib.SetTheory.Ordinal.Family

/-!
# Open games on histories versus positional play on an arena

Source: https://mathoverflow.net/questions/265997
We compare the full finite-priority positional theorem with the
open Gale-Stewart theorem. Arenas are arbitrary serial directed graphs
with perfect information. In the automaton game a vertex records the
input-tree node and state, or the node and the transition selected by
Automaton. Pathfinder chooses a direction at the latter vertex. Tag the
state vertices by the chain priorities, leaving intermediate vertices
untagged. Missing moves can be sent to absorbing losses for the mover.
The theorem covers all such arenas, including infinite trees.

On a history tree, the position contains the entire play so far. Mark
the cylinders of an open payoff and make a hit permanent. This is a
single recurrent priority. In the explicit round formulation below,
I chooses a and II then chooses b. An odd-length witness can be marked
at the end of its round since both alphabets are inhabited.

Two distinctions matter. Even a single recurrent priority may define
a payoff neither open nor closed. And after identifying histories at
an arena vertex, a general clopen payoff can require memory. Thus open
determinacy alone cannot simply be applied to the original parity payoff,
and unfolding alone does not remove memory. We prove the stronger
positional theorem directly by induction and ordinal descent.
-/
namespace OMA.S_mo_265997

def Wins (S A B : Type) (next : S → A → B → S) (goal : S → Prop) : Prop :=
  ∃ (W : S → Prop) (f : S → A) (g : S → A → B),
    (∀ x : ℕ → S, W (x 0) →
      (∀ n, ∃ b, x (n+1) = next (x n) (f (x n)) b) → ∃ n, goal (x n)) ∧
    (∀ x : ℕ → S, ¬ W (x 0) →
      (∀ n, ∃ a, x (n+1) = next (x n) a (g (x n) a)) → ∀ n, ¬ goal (x n))


/-- The first priority set visited infinitely often decides the winner.
A finite chain of nested Rabin pairs is read E₁,F₁,E₂,F₂,... with
losing, winning, losing, winning,... labels and a losing default:
some Fᵢ recurs with its Eᵢ absent precisely when the first recurrent
set has a winning label. The list need not be nested for the theorem. -/
def Often {S : Type} (q : S → Prop) (x : ℕ → S) : Prop :=
  ∀ n, ∃ m ≥ n, q (x m)

noncomputable def outcome {S : Type} (base : Bool) (x : ℕ → S) :
    List ((S → Prop) × Bool) → Bool := by
  classical
  exact List.foldr (fun p r => if Often p.1 x then p.2 else r) base

def follows {S : Type} (E : S → S → Prop) (owner : S → Bool)
    (move : S → S) (c : Bool) (s t : S) :=
  E s t ∧ (owner s = c → t = move s)

def Positional {S : Type} (E : S → S → Prop) (owner : S → Bool)
    (base : Bool) (ps : List ((S → Prop) × Bool)) : Prop :=
  ∃ (side : S → Bool) (move : S → S), (∀ s, E s (move s)) ∧
    ∀ x : ℕ → S, (∀ n, follows E owner move (side (x 0)) (x n) (x (n+1))) →
      outcome base x ps = side (x 0)

/-- Every finite prefix can be extended both ways. -/
def Ambiguous (P : (ℕ → Bool) → Prop) : Prop :=
  ∀ x : ℕ → Bool, ∀ n : ℕ, ∃ y z : ℕ → Bool,
    (∀ i < n, y i = x i ∧ z i = x i) ∧ P y ∧ ¬ P z

def Chain {S : Type} : List ((S → Prop) × (S → Prop)) → Prop
  | [] => True
  | p::ps => (∀ t ∈ ps, ∀ s, p.1 s → t.1 s) ∧ Chain ps

def priorities {S : Type} (ps : List ((S → Prop) × (S → Prop))) :=
  ps.flatMap fun p => [(p.1,false),(p.2,true)]

def Rabin {S : Type} (ps : List ((S → Prop) × (S → Prop))) (x : ℕ → S) :=
  ∃ p ∈ ps, ¬ Often p.1 x ∧ Often p.2 x

/-- Terminal vertices are allowed. The owner unable to move loses. -/
def ChainGame {S : Type} (E : S → S → Prop) (owner : S → Bool)
    (ps : List ((S → Prop) × (S → Prop))) : Prop :=
  ∃ (side : S → Bool) (move : S → S),
    (∀ s, (∃ t, E s t) → E s (move s)) ∧
    (∀ s, (¬ ∃ t, E s t) → side s = (!owner s)) ∧
    (∀ s t, follows E owner move (side s) s t → side t = side s) ∧
    ∀ x : ℕ → S, (∀ n, follows E owner move (side (x 0)) (x n) (x (n+1))) →
      (Rabin ps x ↔ side (x 0) = true)

def history {A : Type} (x : ℕ → A) : ℕ → List A
  | 0 => []
  | n+1 => x n :: history x n

def OpenDetermined (A : Type) (mark : List A → Prop) :=
  ∃ (winner : Bool) (play : List A → A), ∀ x : ℕ → A,
    (∀ n, decide ((history x n).length % 2 = 0) = winner → x n = play (history x n)) →
    ((∃ n, mark (history x n)) ↔ winner = true)

theorem main :
    (∀ (S : Type) (E : S → S → Prop) (owner : S → Bool) (base : Bool)
      (ps : List ((S → Prop) × Bool)), (∀ s, ∃ t, E s t) →
      Positional E owner base ps) ∧
    (∀ (S : Type) (E : S → S → Prop) (owner : S → Bool)
      (ps : List ((S → Prop) × (S → Prop))), Chain ps → ChainGame E owner ps) ∧
    (∀ (S : Type) (target : S → Prop) (x : ℕ → S),
      (∀ n, target (x n) → target (x (n+1))) →
      (Rabin [(fun _ => False,target)] x ↔ ∃ n, target (x n))) ∧
    (∀ (A : Type) [Inhabited A] (mark : List A → Prop), OpenDetermined A mark) ∧
    Ambiguous (Often (fun a : Bool => a = true)) ∧
    (∀ (S A B : Type) [Inhabited A] [Inhabited B]
      (next : S → A → B → S) (goal : S → Prop), Wins S A B next goal) ∧
    (∀ (A B : Type) [Inhabited A] [Inhabited B] (marked : List (A × B) → Prop),
      Wins (List (A × B)) A B (fun h a b => (a,b)::h) marked) ∧
    (¬ ∃ f : ℕ → Bool, ∀ b : Bool, f 1 = b) ∧
    (∃ (write : Bool → Bool) (play : ℕ → Bool → Bool), ∀ b, play 1 (write b) = b) ∧
    (∀ (M : Type) (write : Bool → M) (play : ℕ → M → Bool),
      (∀ b, play 1 (write b) = b) → Function.Injective write) := by sorry

end OMA.S_mo_265997
