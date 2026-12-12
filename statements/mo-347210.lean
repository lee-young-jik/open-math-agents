import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sharp finite-time concentration comparison for a delayed Pólya urn

Source: Matjaž Krnc, https://mathoverflow.net/questions/347210
The question asks for concentration of the color proportion over time.
Condition on the delay schedule, independent of the uniforms used to draw
colors. Every positive schedule is allowed, including out-of-order arrivals.
At any finite horizon only the arrival times up to that horizon matter, so
one can average the conditional formulas over finitely many arrival patterns
even for an unbounded discrete delay law.

Draws start at 0. A copy from draw i is available before draw i + d i.
The initial masses R and G may in particular be positive integer counts.
For any set S of draws through time n-1, let Y be its number of red draws.
Taking S = arrived d n gives red proportion (R + Y)/(R + G + |S|) just
before draw n. Either color can be designated red.

We give the exact generating function E[(1+z)^Y] by a backwards recurrence
on subsets, with a sharp coefficientwise upper bound from the ordinary urn
with the same number of selected draws. Thus the comparison applies to all
positive exponential moments by taking z = exp(t)-1. The bound is attained
at delay one. This addresses finite-time concentration, not a limiting law.
-/

namespace OMA.S_mo_347210
open Finset
noncomputable section

def arrived (d : ℕ → ℕ) (t : ℕ) := (range t).filter fun i => i + d i ≤ t

abbrev History := ℕ → Bool

def red (x : History) (i : ℕ) : ℝ := if x i then 1 else 0

def chance (R G : ℝ) (d : ℕ → ℕ) (t : ℕ) (x : History) :=
  (R + ∑ i ∈ arrived d t, red x i) / (R + G + (arrived d t).card)

def avg (R G : ℝ) (d : ℕ → ℕ) : ℕ → (History → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | t+1, f => avg R G d t fun x =>
      chance R G d t x * f (Function.update x t true) +
      (1 - chance R G d t x) * f (Function.update x t false)

def joint (R G : ℝ) (d : ℕ → ℕ) : ℕ → Finset ℕ → ℝ
  | 0, _ => 1
  | t+1, S =>
    if t ∈ S then
      (R * joint R G d t (S.erase t) +
        ∑ i ∈ arrived d t, joint R G d t (insert i (S.erase t))) /
          (R + G + (arrived d t).card)
    else joint R G d t S

def ordinary (R G : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (R + k) * ordinary R G k / (R + G + k)

theorem main : ∀ (R G : ℝ), 0 < R → 0 < G → ∀ d : ℕ → ℕ, (∀ i, 0 < d i) →
    ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ range n →
    (∀ z : ℝ, avg R G d n (fun x => (1 + z) ^ (S.filter fun i => x i).card) =
      ∑ T ∈ S.powerset, z ^ T.card * joint R G d n T) ∧
    avg R G d n (fun x => ∏ i ∈ S, red x i) = joint R G d n S ∧
    (∀ z : ℝ, 0 ≤ z → avg R G d n (fun x => (1 + z) ^ (S.filter fun i => x i).card) ≤
      ∑ T ∈ S.powerset, z ^ T.card * ordinary R G T.card) ∧
    (∀ (z : ℝ) (k : ℕ), 0 ≤ z →
      avg R G d n (fun x => if k ≤ (S.filter fun i => x i).card then 1 else 0) ≤
        (∑ T ∈ S.powerset, z ^ T.card * ordinary R G T.card) / (1 + z) ^ k) ∧
    joint R G d n S ≤ ordinary R G S.card ∧
    ((∀ i < n, d i = 1) → joint R G d n S = ordinary R G S.card) := by sorry

end
end OMA.S_mo_347210
