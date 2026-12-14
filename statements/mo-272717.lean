import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# A counterexample to one-sided random-oracle inclusion

Source: https://mathoverflow.net/questions/272717
Credit: @lee-young-jik
Reference: C. Bennett and J. Gill, SIAM J. Comput. 10 (1981), p. 110,
definition of acceptable relativized classes.

Encode binary strings in length-lexicographic order by natural numbers.
Use an explicit subclass of uniform indices: a primitive recursive use
bound and a primitive recursive Boolean test on the input and oracle
prefix. These are total oracle machines, and the set of indices need not
itself be effective. We use the operators extensionally.

We impose stronger invariances than required: arbitrary permutations of
strings, and mutual reducibility by the same bounded-prefix programs.
Every polynomial-time oracle reduction fits this format by tabulating
answers up to the maximum possible query length and simulating the
clocked computation. The prefix length can be exponential or larger,
since the uniform indices themselves have no polynomial time bound.

The exceptional set is countable, so the conclusion holds under every
probability law with null singletons, including independent fair bits. The ordinary
classes are obtained with the empty oracle.
-/

namespace OMA.S_mo_272717
open MeasureTheory

abbrev Bits := ℕ → Bool
abbrev Family := Set (Bits → Set ℕ)

def prefixBits (A : Bits) (n : ℕ) := (List.range n).map A

def uniformTest (f : Bits → ℕ → Bool) : Prop :=
  ∃ (u : ℕ → ℕ) (t : ℕ → List Bool → Bool), Primrec u ∧ Primrec₂ t ∧
    ∀ A n, f A n = t n (prefixBits A (u n))

def reduces (B A : Bits) : Prop := ∃ f, uniformTest f ∧ f A = B

def langs (I : Family) (A : Bits) : Set (Set ℕ) := (fun g => g A) '' I

def acceptable (I : Family) : Prop :=
  (∀ g ∈ I, ∃ f, uniformTest f ∧ ∀ A, g A = {n | f A n = true}) ∧
  (∀ (A : Bits) (e : Equiv.Perm ℕ) (L : Set ℕ),
    L ∈ langs I A ↔ e '' L ∈ langs I A) ∧
  (∀ A B, reduces B A → reduces A B → langs I A = langs I B)

theorem main :
    ∃ C D : Family, acceptable C ∧ acceptable D ∧
      {A | ¬ langs C A ⊆ langs D A}.Countable ∧
      (∀ (μ : Measure Bits) [IsProbabilityMeasure μ] [NullSingletonClass μ],
        ∀ᵐ A ∂μ, langs C A ⊆ langs D A) ∧
      ¬ langs C (fun _ => false) ⊆ langs D (fun _ => false) := by
  sorry

end OMA.S_mo_272717
