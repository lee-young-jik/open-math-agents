import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Int.Basic

/-!
# Exact time profiles of nondeterministic recognizers
Source: https://mathoverflow.net/questions/307288
Credit: @lee-young-jik

A characterization by stabilization times of finite lists of input cylinders.
The tape convention matters for exact times. Use any positive finite number of
two-way tapes with heads starting at zero, unit moves or stays, and one input
symbol per cell on tape zero. Each transition costs one. Acceptance is by state.
There is no clock or termination condition on rejecting runs. The maximum of
no accepting times is taken as 0. Only positive length bounds are queried.

The second description uses a finite grammar of shifted literal lists. It uses
no unbounded search in a single round. At round t+1 retain the record t+1 if
some word of length at most min(n,t+1) first matches an initial-state clause.
The question asks for a characterization, so we state equality of the two
classes for every time function, with a pointwise restriction on jumps.
-/

namespace OMA.S_mo_307288

abbrev Sym (a b : ℕ) := Option (Fin a ⊕ Fin b)
abbrev Tape (a b k : ℕ) := Fin (k+1) → ℤ → Sym a b

structure Rule (a b k q : ℕ) where
  src : Fin (q+1)
  dst : Fin (q+1)
  readSym : Fin (k+1) → Sym a b
  writeSym : Fin (k+1) → Sym a b
  dir : Fin (k+1) → Fin 3

structure Table (a b k q : ℕ) where
  edges : List (Rule a b k q)
  finals : List (Fin (q+1))

variable {a b k q : ℕ}

def initial (w : List (Fin a)) : Tape a b k :=
  fun i x => if i = 0 ∧ 0 ≤ x then w[x.toNat]?.map Sum.inl else none

def shift (e : Rule a b k q) (i : Fin (k+1)) (x : ℤ) :=
  x + ((e.dir i).val : ℤ) - 1

def step (e : Rule a b k q) (u : Tape a b k) : Tape a b k :=
  fun i x => if shift e i x = 0 then e.writeSym i else u i (shift e i x)

/-- An accepting path of length at most the given fuel. -/
def accepts (D : Table a b k q) : ℕ → Fin (q+1) → Tape a b k → Prop
  | 0, s, _ => s ∈ D.finals
  | t+1, s, u => s ∈ D.finals ∨
      ∃ e ∈ D.edges, e.src = s ∧ (∀ i, u i 0 = e.readSym i) ∧
        accepts D t e.dst (step e u)

def byTime (D : Table a b k q) (w : List (Fin a)) (t : ℕ) :=
  accepts D t 0 (initial w)

/-- A common upper bound for the shortest accepting times, ignoring nonmembers. -/
def bound (D : Table a b k q) (n t : ℕ) : Prop :=
  ∀ w : List (Fin a), w.length ≤ n → (∃ j, byTime D w j) → byTime D w t

def profile (D : Table a b k q) (T : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → IsLeast {t | bound D n t} (T n)

abbrev Lit (a b k : ℕ) := Fin (k+1) × ℤ × Sym a b
abbrev Clause (a b k : ℕ) := List (Lit a b k)

def reads (e : Rule a b k q) : Clause a b k :=
  (List.finRange (k+1)).map fun i => (i, 0, e.readSym i)

/-- A matching write erases a literal. A conflicting write kills the clause. -/
def pull (e : Rule a b k q) : Clause a b k → Option (Clause a b k)
  | [] => some []
  | (i,x,v)::c =>
      if shift e i x = 0 then
        if e.writeSym i = v then pull e c else none
      else (pull e c).map fun d => (i,shift e i x,v)::d

def base (D : Table a b k q) (s : Fin (q+1)) : List (Clause a b k) :=
  if s ∈ D.finals then [[]] else []

def layer (D : Table a b k q) : ℕ → Fin (q+1) → List (Clause a b k)
  | 0, s => base D s
  | t+1, s => base D s ++ D.edges.flatMap fun e =>
      if e.src = s then
        ((layer D t e.dst).filterMap (pull e)).map (reads e ++ ·)
      else []

def test (D : Table a b k q) (t : ℕ) (w : List (Fin a)) : Bool :=
  (layer D t 0).any fun c => c.all fun z =>
    decide (initial (b := b) (k := k) w z.1 z.2.1 = z.2.2)

def words (a : ℕ) : ℕ → List (List (Fin a))
  | 0 => [[]]
  | n+1 => [] :: (List.finRange a).flatMap fun i => (words a n).map (i :: ·)

def fresh (D : Table a b k q) (n t : ℕ) : Bool :=
  (words a (min n (t+1))).any fun w => test D (t+1) w && !(test D t w)

def records (D : Table a b k q) (T : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → IsGreatest (insert 0 {r : ℕ | ∃ t, r = t+1 ∧ fresh D n t = true} : Set ℕ) (T n)

theorem main : (∀ (a b k q : ℕ) (D : Table a b k q), ∃ T, profile D T) ∧
    ∀ T : ℕ → ℕ,
    ((∃ a b k q : ℕ, ∃ D : Table a b k q, profile D T) ↔
     (∃ a b k q : ℕ, ∃ D : Table a b k q, records D T)) ∧
    (∀ (a b k q : ℕ) (D : Table a b k q), profile D T →
      (∀ n, 1 ≤ n → T n < T (n+1) → n+1 ≤ T (n+1)) ∧
      (∀ w : List (Fin a), (∃ j, byTime D w j) ↔ test D (T (max 1 w.length)) w = true) ∧
      (∀ n t : ℕ, 1 ≤ n → (T n ≤ t ↔
        ∀ w ∈ words a n, (∃ j, byTime D w j) → test D t w = true))) := by
  sorry

end OMA.S_mo_307288
