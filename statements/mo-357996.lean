import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Basic

/-!
# Pointwise minimum time to print truth tables
Source: https://mathoverflow.net/questions/357996
Credit: @lee-young-jik

Read the minimum literally at each length over programs correct on every
length. State both big-O questions without division and address strict savings
by a constant predicate. This quantifier order need not yield a single fast
generator at all lengths. Two binary stacks, one output bit per emit, unary
length input. Macros allow enumeration with a common fuel budget or a literal
length test with literal output, charging for the scan and every bit.
-/
namespace OMA.S_mo_357996

abbrev Word := List Bool
inductive Instr where
  | stop
  | emit (b : Bool) (next : ℕ)
  | push (stack bit : Bool) (next : ℕ)
  | pop (stack : Bool) (empty zero one : ℕ)

abbrev Code := List Instr

def run (C : Code) : ℕ → ℕ → Word → Word → Option Word
  | 0, _, _, _ => none
  | t+1, pc, x, y =>
    match C[pc]? with
    | none => none
    | some .stop => some []
    | some (.emit b j) => (run C t j x y).map (b :: ·)
    | some (.push s b j) =>
        if s then run C t j x (b::y) else run C t j (b::x) y
    | some (.pop s e z o) =>
        match (if s then y else x) with
        | [] => run C t e x y
        | b::bs => run C t (if b then o else z) (if s then x else bs) (if s then bs else y)

def inputs : ℕ → List Word
  | 0 => [[]]
  | n+1 => (inputs n).map (false :: ·) ++ (inputs n).map (true :: ·)

def table (f : Word → Bool) (n : ℕ) := (inputs n).map f

def solves (C : Code) (f : Word → Bool) (B : ℕ → ℕ) :=
  ∀ w, run C (B w.length) 0 w [] = some [f w]

def poly (f : Word → Bool) :=
  ∃ (C : Code) (c k : ℕ), solves C f (fun n => c * (n+1)^k)

inductive Program where
  | machine (C : Code)
  | enumerate (C : Code) (c k : ℕ)
  | branch (k : ℕ) (bits : Word) (other : Program)

def prints : Program → ℕ → Word → ℕ → Prop
  | .machine C, n, out, t => run C t 0 (List.replicate n true) [] = some out
  | .enumerate C c k, n, out, t => ∃ g : Word → Bool,
      (∀ w ∈ inputs n, run C (c*(n+1)^k) 0 w [] = some [g w]) ∧
      out = table g n ∧ t = (c*(n+1)^k + n + 2) * 2^n + 1
  | .branch k bits other, n, out, t =>
      if n = k then out = bits ∧ t = k + 1 + bits.length + 1
      else ∃ s, prints other n out s ∧ t = k + 1 + s

def correct (P : Program) (f : Word → Bool) :=
  ∀ n, ∃ t, prints P n (table f n) t

def best (f : Word → Bool) (n : ℕ) :=
  {t : ℕ | ∃ P, correct P f ∧ prints P n (table f n) t}

theorem main :
    (∀ f : Word → Bool, poly f →
      (∃ P, correct P f) ∧
      ∀ n, ∃ t, IsLeast (best f n) t ∧
        2^n ≤ t ∧ t ≤ 2^n + n + 2 ∧ t ≤ 3 * 2^n ∧
        ∀ C B, solves C f B → t ≤ 3 * 2^n * B n) ∧
    (∃ (C : Code) (f : Word → Bool), poly f ∧ solves C f (fun _ => 2) ∧
      ∀ n t, t ∈ best f n → 2^n * 2 ≤ 2 * t) := by
  sorry
end OMA.S_mo_357996
