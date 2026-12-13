import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

/-!
# Bounded straightedge and compass complexity by existential real certificates
Source: https://mathoverflow.net/questions/507462
Credit: @lee-young-jik

One step adds the entire nonempty intersection of two distinct carriers.
Lines require different defining points. A circle may have radius zero.
Each carrier has two anchors and the pair can occur in either order.
For the input representation allowed by the question we use an isolated
real algebraic target and a supplied construction length bound L. A certificate
of length j has 10j real coordinates (four anchors and a witness per row)
plus two type bits per row. Membership tests expand to disjunctions of
polynomial conditions. The theorem proves the exact decision equivalence,
including binary thresholds capped at L, and bounds the expanded test count.
-/
namespace OMA.S_mo_507462

abbrev Pt := ℝ × ℝ
structure Curve where
  circle : Bool
  a : Pt
  b : Pt

def sq (a b : Pt) := (a.1-b.1)^2 + (a.2-b.2)^2
def onC (c : Curve) (p : Pt) : Prop :=
  if c.circle then sq p c.a = sq c.b c.a
  else (p.1-c.a.1)*(c.b.2-c.a.2) = (p.2-c.a.2)*(c.b.1-c.a.1)

def permitted (c : Curve) := c.circle = true ∨ c.a ≠ c.b

def different (c d : Curve) : Prop :=
  if c.circle then
    if d.circle then c.a ≠ d.a ∨ sq c.b c.a ≠ sq d.b d.a else True
  else if d.circle then True else ¬ onC c d.a ∨ ¬ onC c d.b

abbrev PairC := Curve × Curve
def cross (h : PairC) : Set Pt := {p | onC h.1 p ∧ onC h.2 p}
def proper (h : PairC) := permitted h.1 ∧ permitted h.2 ∧ different h.1 h.2
def anchors (S : Set Pt) (h : PairC) : Prop :=
  h.1.a ∈ S ∧ h.1.b ∈ S ∧ h.2.a ∈ S ∧ h.2.b ∈ S
def seed : Set Pt := {(0,0), (1,0)}

inductive Draw : ℕ → Set Pt → Prop
  | start : Draw 0 seed
  | add {j S} (past : Draw j S) (h : PairC) (ok : proper h)
      (old : anchors S h) (meet : (cross h).Nonempty) : Draw (j+1) (S ∪ cross h)

def makes (p : Pt) (j : ℕ) := ∃ S, Draw j S ∧ p ∈ S

/-- Newest row first. The extra point witnesses nonemptiness only. -/
abbrev Row := PairC × Pt

def available : List Row → Pt → Prop
  | [], p => p = (0,0) ∨ p = (1,0)
  | r::l, p => (onC r.1.1 p ∧ onC r.1.2 p) ∨ available l p

def checkRows : List Row → Prop
  | [] => True
  | r::l => checkRows l ∧ proper r.1 ∧ onC r.1.1 r.2 ∧ onC r.1.2 r.2 ∧
      available l r.1.1.a ∧ available l r.1.1.b ∧
      available l r.1.2.a ∧ available l r.1.2.b

/-- Count binary incidence-pair tests in the four availability calls and
the witness pair of each row. The final query adds one per row. -/
def work : List Row → ℕ
  | [] => 0
  | _::l => work l + 4*l.length + 1

/-- Integer coefficients in increasing order. -/
def value (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | c::cs => c + x * value x cs

def target (f : List ℤ) (lo hi : ℚ) (x : ℝ) :=
  (lo : ℝ) < x ∧ x < hi ∧ value x f = 0

theorem main :
    (∀ p j, makes p j ↔ ∃ l : List Row, l.length = j ∧ checkRows l ∧ available l p) ∧
    (∀ l : List Row, work l + l.length = 2*l.length^2) ∧
    (∀ (f : List ℤ) (lo hi : ℚ) (x : ℝ) (L k : ℕ),
      (∀ y, target f lo hi y ↔ y = x) → makes (x,0) L →
      ((∃ j < k, makes (x,0) j) ↔
        ∃ (l : List Row) (y : ℝ), l.length < min k (L+1) ∧
          target f lo hi y ∧ checkRows l ∧ available l (y,0))) := by
  sorry

end OMA.S_mo_507462
