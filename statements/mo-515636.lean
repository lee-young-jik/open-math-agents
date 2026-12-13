import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faster bracketing with fresh and recurring inputs

Source: https://mathoverflow.net/questions/515636
Credit: @lee-young-jik

The question asks for faster average performance and links a function-evaluation
benchmark. It does not specify a distribution. Here the average is the arithmetic
mean on a stream drawn in any order from a finite workload, counting the initial
training calls too. No case identifiers, derivatives or supplied roots are used.
The result concerns evaluation counts, not wall time or dominance on fresh inputs.

A separate single-input method uses no history. Four projected fixed-chord
steps start at the left endpoint. Two endpoint samples, three new internal
samples (first step reuses the left value), and two final checks cost seven.
A failed check adds 40 bisections reusing the original endpoints. For monotone
functions whose chord map contracts by a factor at most 1/2048, the check
always succeeds. The resulting mixed-batch bound permits all inputs to be
different. No assumption that the linked data meet this condition is made.

The recurring solver indexes old brackets by the interval and three samples. It rechecks
both ends of each proposed interval. A miss costs d additional midpoint queries
and inserts the new interval. K counts cases with the same key. The finite pool
is used only to bound cost, never as solver input. For a pool with distinct keys
the bound is five calls per instance plus at most one d-step search per case.

The final corollary prices the stream against the linked Fortran report's
2451 evaluations per 223 trials. Its collision bound is an explicit hypothesis,
not a claim that exact real arithmetic reproduces floating-point traces.
The comparison uses 40 halvings (relative to the starting width).
-/

namespace OMA.S_mo_515636

abbrev Box := ℝ × ℝ

structure Task where
  f : ℝ → ℝ
  dom : Box

abbrev Key := Box × ℝ × ℝ × ℝ
abbrev Table := Key → List Box

noncomputable def key (p : Task) : Key :=
  (p.dom, p.f p.dom.1, p.f p.dom.2,
    p.f (p.dom.1 + (p.dom.2 - p.dom.1) * (3819660112501051 / 10000000000000000)))

def crosses (p : Task) (b : Box) : Prop :=
  (p.f b.1 ≤ 0 ∧ 0 ≤ p.f b.2) ∨ (p.f b.2 ≤ 0 ∧ 0 ≤ p.f b.1)

def valid (p : Task) : Prop :=
  p.dom.1 ≤ p.dom.2 ∧ ContinuousOn p.f (Set.Icc p.dom.1 p.dom.2) ∧ crosses p p.dom

def fits (p : Task) (d : ℕ) (b : Box) : Prop :=
  p.dom.1 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ p.dom.2 ∧
  (2:ℝ)^d * (b.2 - b.1) ≤ p.dom.2 - p.dom.1 ∧ crosses p b

noncomputable def halve (p : Task) (b : Box) : Box := by
  classical
  let m := (b.1 + b.2) / 2
  exact if crosses p (b.1,m) then (b.1,m) else (m,b.2)

noncomputable def bisect (p : Task) : ℕ → Box
  | 0 => p.dom
  | d+1 => halve p (bisect p d)

noncomputable def probe (p : Task) (d : ℕ) : List Box → Option Box × ℕ
  | [] => (none, 0)
  | b :: bs => by
    classical
    exact if fits p d b then (some b, 2) else
      ((probe p d bs).1, 2 + (probe p d bs).2)

noncomputable def insertBox (t : Table) (p : Task) (b : Box) : Table := by
  classical
  exact fun k => if k = key p then b :: t k else t k

noncomputable def solve (d : ℕ) (t : Table) (p : Task) : Box × ℕ × Table :=
  let z := probe p d (t (key p))
  match z.1 with
  | some b => (b, 3 + z.2, t)
  | none => (bisect p d, 3 + z.2 + d, insertBox t p (bisect p d))

noncomputable def calls (d : ℕ) (t : Table) : List Task → ℕ
  | [] => 0
  | p :: ps => (solve d t p).2.1 + calls d (solve d t p).2.2 ps

noncomputable def bucket (P : Finset Task) (p : Task) : ℕ := by
  classical
  exact (P.filter fun q => key q = key p).card

noncomputable def budget (P : Finset Task) (xs : List Task) : ℕ :=
  (xs.map fun p => 3 + 2 * bucket P p).sum

noncomputable def clip (p : Task) (x : ℝ) : ℝ :=
  max p.dom.1 (min p.dom.2 x)

noncomputable def chord (p : Task) (x : ℝ) : ℝ :=
  x - p.f x * (p.dom.2 - p.dom.1) / (p.f p.dom.2 - p.f p.dom.1)

noncomputable def iterateChord (p : Task) : ℕ → ℝ
  | 0 => p.dom.1
  | n+1 => clip p (chord p (iterateChord p n))

noncomputable def guess (p : Task) : Box :=
  let r := (p.dom.2 - p.dom.1) / 2^41
  (max p.dom.1 (iterateChord p 4 - r), min p.dom.2 (iterateChord p 4 + r))

def regular (p : Task) : Prop :=
  let I := Set.Icc p.dom.1 p.dom.2
  (MonotoneOn p.f I ∨ AntitoneOn p.f I) ∧
  ∀ x ∈ I, ∀ y ∈ I, |chord p x - chord p y| ≤ |x-y| / 2048

noncomputable def single (p : Task) : Box × ℕ := by
  classical
  exact if fits p 40 (guess p) then (guess p, 7) else (bisect p 40, 47)

noncomputable def expense (xs : List Task) : ℕ :=
  (xs.map fun p => (single p).2).sum

noncomputable def exceptions (xs : List Task) : ℕ := by
  classical
  exact (xs.map fun p => if regular p then 0 else 1).sum

theorem main :
    (∀ p : Task, valid p →
      fits p 40 (single p).1 ∧
      (∃ x ∈ Set.Icc (single p).1.1 (single p).1.2, p.f x = 0) ∧
      (regular p → (single p).2 = 7)) ∧
    (∀ xs : List Task, (∀ p ∈ xs, valid p) →
      expense xs ≤ 7 * xs.length + 40 * exceptions xs) ∧
    (∀ xs : List Task, (∀ p ∈ xs, valid p) → xs.length = 223 →
      exceptions xs ≤ 9 → 5 * expense xs < 4 * 2451) ∧
    (∀ (d : ℕ) (t : Table) (p : Task), valid p →
      fits p d (solve d t p).1 ∧
      ∃ x ∈ Set.Icc (solve d t p).1.1 (solve d t p).1.2, p.f x = 0) ∧
    (∀ (P : Finset Task) (d : ℕ) (xs : List Task),
      (∀ p ∈ xs, p ∈ P ∧ valid p) →
      calls d (fun _ => []) xs ≤ budget P xs + d * P.card) ∧
    (∀ (P : Finset Task) (d : ℕ) (xs : List Task),
      (∀ p ∈ xs, p ∈ P ∧ valid p) →
      Set.InjOn key (P : Set Task) →
      calls d (fun _ => []) xs ≤ 5 * xs.length + d * P.card) ∧
    (∀ (P : Finset Task) (xs : List Task) (r : ℕ),
      (∀ p ∈ xs, p ∈ P ∧ valid p) → P.card ≤ 223 →
      xs.length = 223 * r → budget P xs ≤ 1135 * r → 99 ≤ r →
      2 * calls 40 (fun _ => []) xs < 2451 * r) := by
  sorry

end OMA.S_mo_515636
