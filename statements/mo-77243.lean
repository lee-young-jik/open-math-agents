import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Log

/-!
# Generator resources against uniform nondeterministic tests

Source: https://mathoverflow.net/questions/77243
Credit: @lee-young-jik

The question asks how much power suffices. We give a resource tradeoff
and the range-test obstruction, without assuming P = BPP. The tester
is nondeterministic and has no oracle. This is a sufficient upper bound,
not a claim that deterministic EXP alone suffices or is necessary.

Words are fixed-width binary integers with leading zeros. The 2^n entries
of the table, in order, are outputs for the n-bit seeds, each of length 2n.
V n j x y is a deterministic verifier on input x and witness y for test j.
Each query asks if any w-bit witness accepts, implementable by a single
nondeterministic test or an exhaustive scan of at most 2^w witnesses.

For uniform NP, take V to simulate the j-th verifier on a 2n-bit input
for w = n^(floor(log2 n)) steps, with zero-padded witnesses and ignored
unused bits. Each fixed polynomial clock and index are eventually covered.
The verifier can use polynomial time in n+w by universal simulation.
The resource unit counted by the recursion is one existential query.
Both filters are charged. Lists can be processed in time polynomial in
their total length. With an NP oracle for bounded acceptance (unary
clock), this gives 2^O(n) time. Without it, exhaustive search gives
2^O(n+w) time. The oracle, when used, belongs to the generator alone.

For each indexed test the advantage bound in integer counts is
2^(n/2) / 2^n with integer division in the exponent. Conversely the
image of any table can distinguish it, so an efficient generator whose
range is in NP cannot work. This includes deterministic polynomial time
generators, for which the seed itself is a witness.
-/

namespace OMA.S_mo_77243

abbrev Verifier := ℕ → ℕ → ℕ → ℕ → Bool

def query (V : Verifier) (n w j x : ℕ) : Bool :=
  (List.range (2^w)).any (V n j x)

def tests (V : Verifier) (n w : ℕ) : List (ℕ → Bool) :=
  (List.range (n/2)).map (query V n w)

def splitTable (d : ℕ) : List (ℕ → Bool) → List ℕ → List ℕ × ℕ
  | [], xs => (List.replicate (xs.length / d) (xs.headD 0), 0)
  | p :: ps, xs =>
    let a := splitTable d ps (xs.filter p)
    let b := splitTable d ps (xs.filter fun x => !(p x))
    (a.1 ++ b.1, 2 * xs.length + a.2 + b.2)

def generate (V : Verifier) (n w : ℕ) : List ℕ × ℕ :=
  let d := 2^n
  let r := splitTable d (tests V n w) (List.range (d*d))
  (r.1 ++ List.replicate (d - r.1.length) 0, r.2)

def hits (p : ℕ → Bool) (xs : List ℕ) : ℕ := (xs.filter p).length

theorem main :
    (∀ (V : Verifier) (n w : ℕ),
      let d := 2^n
      let r := generate V n w
      r.1.length = d ∧ (∀ x ∈ r.1, x < d*d) ∧
      r.2 = 2*(n/2)*(d*d) ∧
      (∀ j < n/2,
        let p := query V n w j
        let a := d * hits p r.1
        let b := hits p (List.range (d*d))
        a ≤ b + d*2^(n/2) ∧ b ≤ a + d*2^(n/2))) ∧
    (∀ (n : ℕ) (g : List ℕ), g.length = 2^n →
      let p := fun x => decide (x ∈ g)
      hits p g = 2^n ∧ hits p (List.range (2^n * 2^n)) ≤ 2^n) := by
  sorry

end OMA.S_mo_77243
