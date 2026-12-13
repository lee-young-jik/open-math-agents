import Mathlib

/-!
# Computing solutions of ordinary differential equations
Source: https://mathoverflow.net/questions/424258

We give a sufficient input model and a uniform mesh algorithm for scalar
initial value problems. A real output means rational approximations at
requested precision, here on the entire grid of [0,1]. A rational is
encoded as (positive numerator, negative numerator, denominator minus one).
On input N the data routines supply accuracy 1/(N+1). The right-hand side
is queried at time i/(N+1) and a rational state. The constants L and B
are supplied Lipschitz and trajectory speed bounds. The theorem proves
computability of the output codes as well as accuracy, assuming a solution.
It does not presume computable data for arbitrary ODEs.
-/

namespace OMA.S_mo_424258

abbrev Code := ℕ × ℕ × ℕ
abbrev Oracle := ℕ × ℕ × Code → Code

noncomputable def value (v : Code) : ℝ :=
  ((v.1 : ℝ) - v.2.1) / (v.2.2 + 1 : ℝ)

noncomputable def tick (n i : ℕ) : ℝ := (i : ℝ) / (n + 1 : ℝ)

def mesh (L B k : ℕ) : ℕ := (L * (B + 1) + 2) * 3 ^ L * (k + 1)

def update (n : ℕ) (x f : Code) : Code :=
  let d := (n+1) * (f.2.2+1)
  (x.1*d + f.1*(x.2.2+1), x.2.1*d + f.2.1*(x.2.2+1), (x.2.2+1)*d-1)

def table (z : ℕ → Code) (f : Oracle) (n : ℕ) : ℕ → Code
  | 0 => z n
  | i+1 => let x := table z f n i
           update n x (f (n,i,x))

theorem main : ∀ (L B : ℕ) (z : ℕ → Code) (f : Oracle),
    Computable z → Computable f →
    Computable (mesh L B) ∧
    Computable (fun p : ℕ × ℕ => table z f (mesh L B p.1) p.2) ∧
    ∀ (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ),
      ContinuousOn y (Set.Icc 0 1) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt y (F t (y t)) t) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, |F t (y t)| ≤ B) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x v : ℝ,
        |F t x - F u v| ≤ L * (|t-u| + |x-v|)) →
      (∀ n, |y 0 - value (z n)| ≤ 1 / (n + 1 : ℝ)) →
      (∀ n i, i ≤ n → ∀ x, |F (tick n i) (value x) - value (f (n,i,x))| ≤
        1 / (n + 1 : ℝ)) →
      ∀ k i : ℕ, i ≤ mesh L B k + 1 →
        |y (tick (mesh L B k) i) - value (table z f (mesh L B k) i)| ≤
          1 / (k + 1 : ℝ) := by
  sorry

end OMA.S_mo_424258
