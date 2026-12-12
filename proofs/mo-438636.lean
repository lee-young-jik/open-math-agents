import OMAStatements.S_mo_438636
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_438636
open Finset Real OMA.S_mo_438636
variable {X Y : Type} [Fintype X] [DecidableEq Y] (V : X → ℝ) (L : X → Y)

lemma tags (h : ∀ x y, L x = L y → V x = V y) (k : ℕ) :
    (∃ tag : X → Fin k, ∀ x y, L x = L y ↔ V x = V y ∧ tag x = tag y) ↔
    ∀ x, #((fiber V x).image L) ≤ k := by
  constructor
  · rintro ⟨tag,ht⟩ x
    let S := (fiber V x).image L
    have rep (i : ↥S) : ∃ y, V y = V x ∧ L y = i.val := by
      obtain ⟨y,hy,e⟩ := mem_image.mp i.property
      exact ⟨y,(mem_filter.mp hy).2,e⟩
    choose r hr using rep
    have inj : Function.Injective (fun i => tag (r i)) := by
      intro i j e
      apply Subtype.ext
      rw [← (hr i).2, ← (hr j).2]
      exact (ht _ _).mpr ⟨(hr i).1.trans (hr j).1.symm,e⟩
    simpa [S] using Fintype.card_le_of_injective _ inj
  · intro b
    let S := fun v => (univ.filter fun x => V x = v).image L
    have lim (v : ℝ) : #(S v) ≤ k := by
      by_cases e : ∃ x, V x = v
      · obtain ⟨x,rfl⟩ := e
        exact b x
      · push Not at e
        simp [S,e]
    have emb (v : ℝ) : Nonempty (↥(S v) ↪ Fin k) :=
      Function.Embedding.nonempty_of_card_le (by simpa using lim v)
    let enc := fun v => Classical.choice (emb v)
    have mem (x) : L x ∈ S (V x) := mem_image_of_mem _ (by simp)
    refine ⟨fun x => enc (V x) ⟨L x,mem x⟩,?_⟩
    intro x y
    have aux (v w : ℝ) (a : L x ∈ S v) (b : L y ∈ S w) (eq : v = w) :
        L x = L y ↔ enc v ⟨L x,a⟩ = enc w ⟨L y,b⟩ := by
      subst w
      rw [(enc v).injective.eq_iff, Subtype.mk.injEq]
    constructor
    · intro e
      exact ⟨h _ _ e,(aux _ _ _ _ (h _ _ e)).mp e⟩
    · rintro ⟨e,g⟩
      exact (aux _ _ _ _ e).mpr g

lemma entropy [Nonempty X] (h : ∀ x y, L x = L y → V x = V y) :
    0 ≤ uncertainty V L ∧ (uncertainty V L = 0 ↔ ∀ x y, V x = V y → L x = L y) := by
  have sub (x) : fiber L x ⊆ fiber V x := fun y hy =>
    mem_filter.mpr ⟨mem_univ _,h y x (mem_filter.mp hy).2⟩
  have pos (x) : 0 < (#(fiber L x) : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨x,by simp [fiber]⟩ : 0 < #(fiber L x))
  have nn (x) (_ : x ∈ (univ : Finset X)) :
      0 ≤ log (#(fiber V x)) - log (#(fiber L x)) :=
    sub_nonneg.mpr (log_le_log (pos x) (by exact_mod_cast card_le_card (sub x)))
  have d : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold uncertainty
  refine ⟨div_nonneg (sum_nonneg nn) d.le,?_⟩
  rw [div_eq_zero_iff, or_iff_left d.ne', sum_eq_zero_iff_of_nonneg nn]
  constructor
  · intro e x y v
    by_contra ne
    have s : fiber L y ⊂ fiber V y := ⟨sub y,fun rev =>
      ne (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ x,v⟩))).2⟩
    exact (sub_pos.mpr (log_lt_log (pos y) (by exact_mod_cast card_lt_card s :
      (#(fiber L y) : ℝ) < #(fiber V y)))).ne' (e y (mem_univ y))
  · intro e x _
    have eq : fiber L x = fiber V x := Subset.antisymm (sub x) fun y hy =>
      mem_filter.mpr ⟨mem_univ _,e y x (mem_filter.mp hy).2⟩
    rw [eq,sub_self]

lemma zeros (x y : ℝ) :
    bottom x y ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
  have nn (a b : ℝ) : 0 ≤ landscape a b := by unfold landscape; positivity
  have aux (a b : ℝ) : a^2+b^2 = 0 ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
    · rintro ⟨rfl,rfl⟩
      norm_num
  have e : bottom x y ↔ landscape x y = 0 := by
    constructor
    · intro h
      exact le_antisymm (by simpa [landscape] using h 0 0) (nn _ _)
    · intro z a b
      rw [z]
      exact nn a b
  simp only [e,landscape,mul_eq_zero,aux,sub_eq_zero,or_assoc]

end OMA.P_mo_438636

open OMA.P_mo_438636 OMA.S_mo_438636 in
theorem OMA.solution : type_of% @OMA.S_mo_438636.main := by
  refine ⟨?_,?_,zeros,?_,?_⟩
  · intro X Y _ _ _ V L h
    exact ⟨(entropy V L h).1,(entropy V L h).2,tags V L h⟩
  · intro x y
    unfold landscape
    ring
  · rintro ⟨d,h⟩
    have a := h 0 0 ((zeros _ _).mpr (by simp))
    have b := h 1 2 ((zeros _ _).mpr (by simp))
    norm_num [landscape] at a b
    exact b a
  · intro x y a b h k
    rcases (zeros _ _).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases (zeros _ _).mp k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
