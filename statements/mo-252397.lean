import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Partial information at a single reversible tangle interaction

Source: https://mathoverflow.net/questions/252397
We compare a quandle crossing with the two-source Williams-Beer I_min
decomposition (arXiv:1004.2515, arXiv:1404.2862). Fix the input registers
X,Y as the sources. The observed target is the updated patient X ▷ Y,
not the full outgoing pair. With independent uniform inputs and Latin
translations the target is pure synergy. Yet the full outgoing pair
(X ▷ Y,Y) recovers both inputs. For an involutory update the next identical
crossing restores X, and its PID is entirely unique to X. Thus intermediate
one-wire PID need not be invariant under inserting a cancelling pair.
This is a local comparison, not an equivalence of the two theories.

Specific information is averaged over the input pairs producing z,
using the log ratio of posterior and prior multiplicities for the
observed source value. Information and redundancy are averaged over
uniform input pairs, so target values have their induced frequencies.
For the three-symbol rule, even knowing whether the two inputs agree
leaves ambiguity at fixed target. A single strict-order comparison then
recovers the whole input pair. The order is on the chosen labels.
-/
namespace OMA.S_mo_252397
open Finset Real
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

def level (T : A × A → A) (z : A) := univ.filter fun w => T w = z

def spec {B : Type} [DecidableEq B] (T : A × A → A) (f : A × A → B) (z : A) :=
  (∑ w ∈ level T z, log
    ((#((level T z).filter fun v => f v = f w) : ℝ) * Fintype.card (A × A) /
    ((#(level T z) : ℝ) * #(univ.filter fun v => f v = f w)))) / #(level T z)

def avg (T : A × A → A) (h : A → ℝ) :=
  (∑ w : A × A, h (T w)) / Fintype.card (A × A)

def pid (T : A × A → A) : ℝ × ℝ × ℝ × ℝ :=
  let x := spec T Prod.fst
  let y := spec T Prod.snd
  let r := avg T (fun z => min (x z) (y z))
  (r,avg T x - r,avg T y - r,avg T (spec T id) - avg T x - avg T y + r)

def crossing (op : A → A → A) : Prop :=
  (∀ x, op x x = x) ∧ (∀ x y, op (op x y) y = x) ∧
  (∀ x y z, op (op x y) z = op (op x z) (op y z)) ∧
  ∀ x, Function.Bijective (op x)

def tri (x y : Fin 3) := 2*y-x
def seen (w : Fin 3 × Fin 3) := (tri w.1 w.2,decide (w.1 = w.2))

theorem main :
    (∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
      (op : A → A → A), crossing op →
      Function.Involutive (fun w : A × A => (op w.1 w.2,w.2)) ∧
      pid (fun w : A × A => op w.1 w.2) = (0,0,0,log (Fintype.card A)) ∧
      pid (fun w : A × A => op (op w.1 w.2) w.2) = (0,log (Fintype.card A),0,0)) ∧
    crossing tri ∧ ¬ Function.Injective seen ∧
    Function.Injective (fun w => (seen w,decide (w.1 < w.2))) := by sorry

end
end OMA.S_mo_252397
