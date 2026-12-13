import Mathlib

/-!
# Gaussian regularization of a nearest-neighbor lattice energy
Source: https://mathoverflow.net/questions/251609

A direct application of the proposed method, rather than a bibliography.
Use an infinite chain and an arbitrary translation-invariant bond interaction.
Write t = 1/s², so the large-spread limit is t → 0 from above. Site energies
of vertex models are included by ignoring the second input. We treat pairs
whose bond-energy difference is a constant plus a discrete Laplacian of
a bounded potential plus an absolutely summable defect. The Laplacian need
not decay (e.g. alternating energies). The individual energies may diverge.

The theorem gives the exact divergent term, a necessary and sufficient
condition within this class and the value of every finite limit.
-/

namespace OMA.S_mo_251609
open Filter Topology

noncomputable def weight (t : ℝ) (i : ℤ) := Real.exp (-(t * (i : ℝ) ^ 2))

noncomputable def mass (t : ℝ) := ∑' i : ℤ, weight t i

def bounded (a : ℤ → ℝ) : Prop := ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |a i| ≤ B

def lap (a : ℤ → ℝ) (i : ℤ) := a (i+1) + a (i-1) - 2 * a i

def bond {S : Type} (J : S → S → ℝ) (x : ℤ → S) (i : ℤ) := J (x i) (x (i+1))

noncomputable def energy (a : ℤ → ℝ) (t : ℝ) := ∑' i : ℤ, weight t i * a i

/-- Two vertex configurations with equal mean, an alternating
background in their difference and a single extra unit at the origin. -/
def stripe (i : ℤ) : ℝ := if i % 2 = 0 then 1 else -1
def sample (i : ℤ) : ℝ := 2 + stripe i + if i = 0 then 1 else 0

theorem main : Tendsto mass (𝓝[>] (0 : ℝ)) atTop ∧
    (∀ a : ℤ → ℝ, bounded a → ∀ t : ℝ, 0 < t → Summable (fun i => weight t i * a i)) ∧
    (Tendsto (energy sample) (𝓝[>] 0) atTop ∧
      Tendsto (energy (fun _ => 2)) (𝓝[>] 0) atTop ∧
      Tendsto (fun t => energy sample t - energy (fun _ => 2) t) (𝓝[>] 0) (𝓝 1)) ∧
    ∀ (S : Type) (J : S → S → ℝ) (x y : ℤ → S) (c : ℝ) (u r : ℤ → ℝ),
      bounded (bond J x) → bounded (bond J y) → bounded u → Summable r →
      (∀ i, bond J x i - bond J y i = c + lap u i + r i) →
      Tendsto (fun t => energy (bond J x) t - energy (bond J y) t - mass t * c)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑' i, r i)) ∧
      ∀ L : ℝ, Tendsto (fun t => energy (bond J x) t - energy (bond J y) t)
        (𝓝[>] (0 : ℝ)) (𝓝 L) ↔ c = 0 ∧ L = ∑' i, r i := by
  sorry

end OMA.S_mo_251609
