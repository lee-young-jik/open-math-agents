import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.Order
import Mathlib.Logic.Denumerable

-- MathOverflow 422978, TPC (CC BY-SA), https://mathoverflow.net/questions/422978
namespace OMA.S_mo_422978

/-- Use distinct zeros or count copies by the order of the completed zeta function
(which has the same zeros with the same orders in the open strip). -/
def ZeroCopy (mult : Bool) :=
  {p : ℂ × ℕ // 0 < p.1.re ∧ p.1.re < 1 ∧ riemannZeta p.1 = 0 ∧
    p.2 < (if mult then analyticOrderNatAt completedRiemannZeta p.1 else 1)}

/-- Symmetrize the enumerated series by a permutation, then apply the index
Dirichlet regulator. A value is obtained by analytic continuation to zero. -/
def Regularizes {b : Bool} (r : Equiv.Perm (ZeroCopy b)) (e : ℕ ≃ ZeroCopy b)
    (f : ℂ → ℂ) (v : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {1}ᶜ ∧ F 0 = v ∧
    ∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => ((f (e n).val.1 + f (r (e n)).val.1) / 2) /
        ((n : ℂ) + 1) ^ s) (F s)

/-- Existence for one explicit prescription, without asserting canonicity.
Reflection permutes the actual zero family. Averaging preserves any ordinary
summable family. In the infinite case every enumeration gives the same two
regularized values, and in the finite case ordinary sums suffice. -/
theorem main :
    ∀ b : Bool, ∃ r : Equiv.Perm (ZeroCopy b),
      (∀ z, (r z).val = (1 - z.val.1, z.val.2)) ∧
      (∀ (g : ZeroCopy b → ℂ) (a : ℂ), HasSum g a →
        HasSum (fun z => (g z + g (r z)) / 2) a) ∧
      ((Finite (ZeroCopy b) ∧
        HasSum (fun _ : ZeroCopy b => (1 : ℂ)) (Nat.card (ZeroCopy b) : ℂ) ∧
        HasSum (fun z : ZeroCopy b => z.val.1) ((Nat.card (ZeroCopy b) : ℂ) / 2)) ∨
       (Nonempty (ℕ ≃ ZeroCopy b) ∧ ∀ e : ℕ ≃ ZeroCopy b,
        Regularizes r e (fun _ => 1) (-1 / 2) ∧ Regularizes r e id (-1 / 4))) := by
  sorry

end OMA.S_mo_422978