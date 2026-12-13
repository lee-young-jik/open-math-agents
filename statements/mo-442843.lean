import Mathlib

/-!
# One nonidentity element versus a full generating set
Source: https://mathoverflow.net/questions/442843

An existential answer using an order promise. For odd n consider the
dihedral group of order 2n times m+2 binary coordinates. Allow EVERY
hidden subgroup of order 2^(m+2). Three ordinary oracle values suffice
for a nonidentity element. Full recovery includes the odd dihedral
order-two HSP by a one-query lift, and on these instances every explicit
generating set has at least m members. In the usual fixed-width encoding,
with m growing like log n and linear-size labels, this gives linear work
versus at least quadratic output bits. The algorithm is deterministic
and thus also available to quantum algorithms. This is an output-time
gap, not a quantum query lower bound or a separation on bare dihedral
groups. For background see Kuperberg, arXiv:quant-ph/0302112, and
Fenner and Zhang, arXiv:cs/0610086, on related reductions.
-/

namespace OMA.S_mo_442843

abbrev Bit := Multiplicative (ZMod 2)
abbrev Vec (m : ℕ) := Multiplicative (Fin m → ZMod 2)
abbrev Base (n m : ℕ) := DihedralGroup n × Vec m
abbrev Ambient (n m : ℕ) := Base n m × Bit × Bit

def Hides {G : Type} [Group G] {Y : Type} (f : G → Y) (H : Subgroup G) : Prop :=
  ∀ x y, f x = f y ↔ x⁻¹ * y ∈ H

def probe {n m : ℕ} (u v : Bit) : Ambient n m := (1,u,v)

def bit : Bit := Multiplicative.ofAdd 1

def pick {n m : ℕ} {Y : Type} [DecidableEq Y] (a b c : Y) : Ambient n m :=
  if a = b then probe bit 1 else if a = c then probe 1 bit else probe bit bit

def liftOracle {n : ℕ} (m : ℕ) {Y : Type} (f : DihedralGroup n → Y) (x : Ambient n m) :
    Y × Bit := (f x.1.1, x.2.2)

theorem main : ∀ n m : ℕ, Odd n →
    (∀ (H : Subgroup (Ambient n m)), Nat.card H = 2 ^ (m+2) →
      ∀ (Y : Type) [DecidableEq Y] (f : Ambient n m → Y), Hides f H →
        let g : Ambient n m := pick (f 1) (f (probe bit 1)) (f (probe 1 bit))
        g ≠ 1 ∧ g ∈ H) ∧
    (∀ (K : Subgroup (DihedralGroup n)), Nat.card K = 2 →
      ∀ (Y : Type) (f : DihedralGroup n → Y), Hides f K →
        ∃ H : Subgroup (Ambient n m), Nat.card H = 2 ^ (m+2) ∧
          Hides (liftOracle m f) H ∧
          ∀ S : Finset (Ambient n m), Subgroup.closure (S : Set (Ambient n m)) = H →
            Subgroup.closure ((fun x : Ambient n m => x.1.1) '' (S : Set (Ambient n m))) = K ∧
            m ≤ S.card) := by
  sorry

end OMA.S_mo_442843
