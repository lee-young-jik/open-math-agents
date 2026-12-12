import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# What information about a minimum is lost by recording only its value?

Source: https://mathoverflow.net/questions/438636
We address the partition question. Index a finite nonempty collection of
minima uniformly by X. The finer label L may be the orbit under a chosen
group of objective-preserving symmetries. V records the objective value.
An orbit determines a value. The conditional entropy H(L|V) in nats is
the average log ratio of the two fiber sizes. We characterize its zero
case and the exact alphabet needed to refine V to the partition L.
The latter is a worst-case requirement, distinct from average information.

For an explicit swap-invariant polynomial on the plane we classify the
global minima (hence also local minima). A value-only classifier fails
to recover the swap orbits. One equality test suffices. This does not
assert that a partition determines the topology of the whole landscape.
-/
namespace OMA.S_mo_438636
open Finset Real
noncomputable section

variable {X : Type} [Fintype X]

def fiber {Y : Type} [DecidableEq Y] (f : X → Y) (x : X) :=
  univ.filter fun y => f y = f x

def uncertainty {Y : Type} [DecidableEq Y] (V : X → ℝ) (L : X → Y) : ℝ :=
  (∑ x, (log (#(fiber V x)) - log (#(fiber L x)))) / Fintype.card X

def landscape (x y : ℝ) :=
  (x^2+y^2)*((x-1)^2+(y-2)^2)*((x-2)^2+(y-1)^2)

def bottom (x y : ℝ) := ∀ a b, landscape x y ≤ landscape a b

theorem main :
    (∀ (X Y : Type) [Fintype X] [Nonempty X] [DecidableEq Y]
      (V : X → ℝ) (L : X → Y), (∀ x y, L x = L y → V x = V y) →
      0 ≤ uncertainty V L ∧
      (uncertainty V L = 0 ↔ ∀ x y, V x = V y → L x = L y) ∧
      (∀ k : ℕ, (∃ tag : X → Fin k, ∀ x y,
        L x = L y ↔ V x = V y ∧ tag x = tag y) ↔
        ∀ x, #((fiber V x).image L) ≤ k)) ∧
    (∀ x y, landscape x y = landscape y x) ∧
    (∀ x y, bottom x y ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) ∧
    (¬ ∃ d : ℝ → Prop, ∀ x y, bottom x y → (d (landscape x y) ↔ x = y)) ∧
    (∀ x y a b, bottom x y → bottom a b →
      ((x = y ↔ a = b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a))) := by sorry

end
end OMA.S_mo_438636
