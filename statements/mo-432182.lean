import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod

/-!
# A kernel model of conditional perplexity for finite groups

Source: GeoffChurch, https://mathoverflow.net/questions/432182
For the question about Grp, take finite groups with uniform input. The
pushforward is defined by counting the actual fibers. Conditional perplexity
is input perplexity divided by output perplexity, with the latter evaluated
on its support. This is the exponential of entropy loss.

The proposed object is the kernel group itself. Every inhabited fiber is
a torsor for it. Composition lifts the numerical product rule to an exact
sequence of groups, retaining only the part of the second kernel accessible
from the first map. The final group is the whole second kernel for a
surjective first map. No splitting as groups is assumed.

This gives one concrete construction in the finite group setting of the
question. It does not assert uniqueness or an extension to all regular
categories. The numerical product formula is a standard consequence of
the first isomorphism theorem.
-/
namespace OMA.S_mo_432182
open Classical
noncomputable section

def pp {A : Type} [Fintype A] (p : A → ℝ) := (∏ a, p a ^ p a)⁻¹

def uniform (A : Type) [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

variable {G H K : Type} [Group G] [Group H] [Group K]

def output [Fintype G] (f : G →* H) (y : f.range) : ℝ :=
  (Fintype.card {x : G // f x = y.val} : ℝ) / Fintype.card G

def loss [Fintype G] [Fintype H] (f : G →* H) : ℝ :=
  pp (uniform G) / pp (output f)

theorem main : ∀ (G H K : Type) [Group G] [Group H] [Group K]
    [Fintype G] [Fintype H] [Fintype K] (f : G →* H) (g : H →* K),
    (∀ y : f.range, ∃ e : f.ker ≃ {x : G // f x = y.val},
      ∀ a b : f.ker, (e (a * b)).val = (e a).val * b.val) ∧
    loss f = (Fintype.card f.ker : ℝ) ∧
    (∃ (j : f.ker →* (g.comp f).ker)
       (q : (g.comp f).ker →* ↥(g.ker ⊓ f.range : Subgroup H)),
      (∀ x, (j x).val = x.val) ∧ (∀ x, (q x).val = f x.val) ∧
      Function.Injective j ∧ Function.Surjective q ∧ j.range = q.ker) ∧
    loss (g.comp f) = loss f * (Fintype.card ↥(g.ker ⊓ f.range : Subgroup H) : ℝ) ∧
    (Function.Surjective f → loss (g.comp f) = loss f * loss g) := by sorry

end
end OMA.S_mo_432182
