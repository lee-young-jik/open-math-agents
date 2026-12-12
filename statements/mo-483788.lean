import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# The alternating double cover of a digraph

Source: stefanabikaram, https://mathoverflow.net/questions/483788

The name is alternating double cover (ADC). See R. Mizzi, Lifting and
Folding: A Framework for Unstable Graphs and TF-Cousins, arXiv:2603.27559,
pp. 3-4, definition preceding Theorem 3.2 and Theorem 3.2, citing
R. Mizzi, Two-Fold Automorphisms, PhD thesis, University of Malta (2015).
The product description also appears in M. Wrochna's comment on MO.

We identify the exact directed construction (including isolated copies)
with the direct product by the single arc false → true. We then prove
the two-fold isomorphism characterization for all finite digraphs, even
when a cover isomorphism need not respect the parts. Keeping track of
which copies belong together recovers ordinary digraph isomorphism.

To quantify the distinction, all loopless permutation digraphs on four
vertices have isomorphic covers. One bit from the original digraph,
whether the arc leaving 0 is reciprocated, is necessary and sufficient
to determine its isomorphism class within this family.
-/
namespace OMA.S_mo_483788
variable {V W : Type}

def iso (G : V → V → Prop) (H : W → W → Prop) :=
  ∃ e : V ≃ W, ∀ x y, G x y ↔ H (e x) (e y)

def adc (G : V → V → Prop) (x y : V × Bool) :=
  x.2 = false ∧ y.2 = true ∧ G x.1 y.1

def arcProduct (G : V → V → Prop) (x y : V × Bool) :=
  G x.1 y.1 ∧ (x.2,y.2) = (false,true)

def tf (G : V → V → Prop) (H : W → W → Prop) :=
  ∃ a b : V ≃ W, ∀ x y, G x y ↔ H (a x) (b y)

def mate (x : V × Bool) := (x.1,!x.2)

def paired (G : V → V → Prop) (H : W → W → Prop) :=
  ∃ e : (V × Bool) ≃ (W × Bool), (∀ x, (e x).2 = x.2) ∧
    (∀ x, e (mate x) = mate (e x)) ∧ ∀ x y, adc G x y ↔ adc H (e x) (e y)

abbrev Four := Fin 4
def dig (p : Equiv.Perm Four) (x y : Four) := p x = y
def free (p : Equiv.Perm Four) := ∀ x, p x ≠ x
def back (p : Equiv.Perm Four) := p (p 0) = 0

theorem main :
    (∀ (V : Type) (G : V → V → Prop), adc G = arcProduct G) ∧
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : V → V → Prop) (H : W → W → Prop),
      iso (adc G) (adc H) ↔ tf G H) ∧
    (∀ (V W : Type) (G : V → V → Prop) (H : W → W → Prop), paired G H ↔ iso G H) ∧
    (∀ p q : Equiv.Perm Four, free p → free q →
      iso (adc (dig p)) (adc (dig q)) ∧ (iso (dig p) (dig q) ↔ (back p ↔ back q))) ∧
    (∃ p q : Equiv.Perm Four, free p ∧ free q ∧ back p ∧ ¬ back q) := by sorry

end OMA.S_mo_483788
