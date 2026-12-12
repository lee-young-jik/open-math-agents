import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Incidence between consecutive CW skeleta

Source: https://mathoverflow.net/questions/372490
Use the unsigned incidence convention in Sam Hopkins's comment. Rows
are the n-cells and columns the (n+1)-cells. The entry is one exactly
when the open lower cell meets the attaching image of the upper cell.
We prove that this is equivalent to intersecting the closure of the open
upper cell in a Hausdorff CW complex. Closure finiteness gives finite
columns, with no finiteness or regularity restriction on the complex.
We construct the unique map of free abelian groups with these columns
and characterize exactly when the transpose also acts on finite chains.

As Allen Hatcher notes there, integer cellular boundaries use attaching
degrees (Algebraic Topology, section 2.2, cellular boundary formula).
An unsigned incidence matrix need not square to zero across two levels.
We include a separate algebraic test for signing any family of two-path
intervals. A bit encodes the sign on each incidence. A diamond lists the
two incidences on one route, then the two on the other. An obstruction is
an odd finite sum of diamond equations in which every incidence occurs
evenly. This tests cancellation, not realization by attaching maps.
-/
namespace OMA.S_mo_372490
open Topology CWComplex
noncomputable section

variable {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C]

def touches (n : ℕ) (i : cell C n) (j : cell C (n+1)) :=
  (openCell n i ∩ cellFrontier (n+1) j).Nonempty

def incidence (n : ℕ) : Matrix (cell C n) (cell C (n+1)) ℤ := by
  classical
  exact Matrix.of (fun i j => if touches C n i j then 1 else 0)

def acts {I J : Type} (M : Matrix I J ℤ) :=
  ∃! T : (J →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ), ∀ i j, T (Finsupp.single j 1) i = M i j

abbrev Bit := ZMod 2
def sgn (a : Bit) : ℤ := if a = 0 then 1 else -1

def cancels (a b c d : Bit) := sgn a * sgn b + sgn c * sgn d = 0

abbrev Diamond (E : Type) := E × E × E × E

def equation {E : Type} (q : Diamond E) : (E →₀ Bit) × Bit :=
  (Finsupp.single q.1 1 + Finsupp.single q.2.1 1 +
    Finsupp.single q.2.2.1 1 + Finsupp.single q.2.2.2 1, 1)

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C] (n : ℕ),
      (∀ (i : cell C n) (j : cell C (n+1)),
        (incidence C n i j = 1 ↔ (openCell n i ∩ closure (openCell (n+1) j)).Nonempty) ∧
        (incidence C n i j = 0 ↔ ¬ touches C n i j)) ∧
      (∀ j, {i | incidence C n i j ≠ 0}.Finite) ∧
      acts (incidence C n) ∧
      (acts (incidence C n).transpose ↔ ∀ i, {j | touches C n i j}.Finite)) ∧
    (∀ a b c d : Bit, cancels a b c d ↔ a+b+c+d = 1) ∧
    (¬ cancels 0 0 0 0 ∧ cancels 0 0 0 1) ∧
    (∀ (E : Type) (D : Set (Diamond E)),
      (∃ s : E → Bit, ∀ q ∈ D, cancels (s q.1) (s q.2.1) (s q.2.2.1) (s q.2.2.2)) ↔
      ((0,1) : (E →₀ Bit) × Bit) ∉ Submodule.span Bit (equation '' D)) := by sorry

end
end OMA.S_mo_372490
