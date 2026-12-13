import Mathlib.Order.WithBot
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-!
# Infinite positions in 3D Chomp

Source: Thomas, MathOverflow 357803, https://mathoverflow.net/questions/357803
Credit: @lee-young-jik

We ask whether the displayed losing position is unique up to exchange
of the two finite axes. A refutation requires another losing board.
Rows and columns start at zero. A height h contains all cubes at levels
k < h, with top denoting omega. A bite at (i,j,k) clips the southeast
rectangle to height k. Taking the poisoned cube loses immediately, so
that bite is omitted. The board with just the poison has no safe move.
No bound is imposed on finite heights or on the level of a bite.
-/
namespace OMA.S_mo_357803

abbrev Cell := Fin 3 × Fin 3
abbrev Board := Cell → WithTop ℕ

def Quadruple (b : Board) : Prop :=
  Antitone b ∧ (Finset.univ.filter fun u => b u = ⊤).card = 4

def bite (b : Board) (u : Cell) (k : ℕ) : Board :=
  fun v => if u ≤ v then min (b v) (k : WithTop ℕ) else b v

def SafeMove (b c : Board) : Prop :=
  ∃ (u : Cell) (k : ℕ), (k : WithTop ℕ) < b u ∧
    (u ≠ (0,0) ∨ k ≠ 0) ∧ c = bite b u k

/-- Every legal bite strictly decreases the board in the pointwise order.
The finite product of well-quasi-orders is well founded for strict descent. -/
def Losing : Board → Prop :=
  (wellFounded_lt (α := Board)).fix (C := fun _ => Prop)
    (fun b prev => ∀ (c : Board) (h : c < b), SafeMove b c → ¬ prev c h)

/-- Rows of the source example are (ω,ω,1), (ω,ω,1), (2,0,0). -/
def exampleBoard : Board :=
  fun u => if u.1 < 2 then (if u.2 < 2 then ⊤ else ↑(1 : ℕ))
    else if u.2 = 0 then ↑(2 : ℕ) else ↑(0 : ℕ)

theorem main : ∀ b : Board, Quadruple b → Losing b →
    b = exampleBoard ∨ b = exampleBoard ∘ Prod.swap := by sorry

end OMA.S_mo_357803
