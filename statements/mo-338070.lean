import Mathlib.Topology.Homotopy.Lifting

/-!
# Detecting essential simple loops via covering spaces

Source: Ivan Meir, https://mathoverflow.net/questions/338070
We answer the request for sufficient conditions on spaces, including
subspaces of Euclidean space. We give an exact test within the class
admitting an arc-connected simply connected covering space.

A simple loop is injective apart from its two endpoints. Essential means
non-nullhomotopic relative to the basepoint. The first conclusion needs
neither simple connectivity upstairs nor surjectivity: even one arc
joining distinct points in a common fibre suffices. The lift endpoint test detects nullhomotopy when the cover is simply connected. The final part gives
a dichotomy using only injectivity of the covering projection.
-/
namespace OMA.S_mo_338070
open Function
open scoped unitInterval


def Essential (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (x : X) (γ : Path x x), ¬ γ.Homotopic (Path.refl x)

def SimpleEssential (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (x : X) (γ : Path x x), (¬ γ.Homotopic (Path.refl x)) ∧
    ∀ s t : I, s < t → γ s = γ t → s = 0 ∧ t = 1

theorem main : ∀ (E X : Type) [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    (p : E → X) (hp : IsCoveringMap p),
    ((∃ f : C(I, E), Injective f ∧ p (f 0) = p (f 1)) → SimpleEssential X) ∧
    (SimplyConnectedSpace E → ∀ (g : C(I, E)), p (g 0) = p (g 1) →
      ((ContinuousMap.comp (⟨p,hp.continuous⟩ : C(E,X)) g).HomotopicRel
        (.const I (p (g 0))) {0,1} ↔ g 0 = g 1)) ∧
    (Surjective p → SimplyConnectedSpace E →
      (∀ a b : E, a ≠ b → ∃ f : C(I, E), Injective f ∧ f 0 = a ∧ f 1 = b) →
      (Essential X ↔ ¬ Injective p) ∧ (Essential X ↔ SimpleEssential X)) := by sorry

end OMA.S_mo_338070
