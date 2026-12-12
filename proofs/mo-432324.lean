import OMAStatements.S_mo_432324
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_432324
open Finset OMA.S_mo_432324
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

def hits (A B C : Finset (ZMod p)) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if x+y ∈ C then 1 else 0

omit [Fact p.Prime] in
lemma symmHits (A B C : Finset (ZMod p)) : hits A B C = hits B A C := by
  unfold hits
  rw [sum_comm]
  simp only [add_comm]

omit [Fact p.Prime] in
lemma area (A B C : Finset (ZMod p)) : hits A B C ≤ #A * #B := by
  unfold hits
  apply le_trans (sum_le_card_nsmul A _ (#B) ?_) (by simp)
  intro x _
  simp only [sum_boole, Nat.cast_id]
  exact card_filter_le _ _

omit [Fact p.Prime] in
lemma strip (A B C : Finset (ZMod p)) : hits A B C ≤ #B * #C := by
  rw [symmHits]
  unfold hits
  apply le_trans (sum_le_card_nsmul B _ (#C) ?_) (by simp)
  intro x _
  simp only [sum_boole, Nat.cast_id]
  rw [← card_image_of_injective _ (add_right_injective x)]
  exact card_le_card (by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp ha).2)

omit [Fact p.Prime] in
lemma splitHits (A B C : Finset (ZMod p)) :
    hits A B C = hits (A ∪ B) (A ∩ B) C + hits (A \ B) (B \ A) C := by
  have part (X Y Z : Finset (ZMod p)) : hits (X \ Y) Z C + hits (X ∩ Y) Z C = hits X Z C := by
    unfold hits
    simpa using sum_sdiff (f := fun x => ∑ y ∈ Z, if x+y ∈ C then (1:ℕ) else 0)
      (inter_subset_left (s₁ := X) (s₂ := Y))
  have h := part A B B
  have j := part B A (A \ B)
  have l := part A B (A ∩ B)
  have w : hits (A ∪ B) (A ∩ B) C + hits (A ∩ B) (A ∩ B) C =
      hits A (A ∩ B) C + hits B (A ∩ B) C := sum_union_inter
  rw [inter_comm B A, symmHits (B \ A), symmHits (A ∩ B), symmHits B] at j
  rw [symmHits (A ∩ B)] at h
  omega

def shift (B : Finset (ZMod p)) (e : ZMod p) := B.image (fun y => y+e)

omit [Fact p.Prime] in
lemma size (B : Finset (ZMod p)) (e : ZMod p) : #(shift B e) = #B :=
  card_image_of_injective _ (add_left_injective e)

omit [Fact p.Prime] in
lemma translate (A B C : Finset (ZMod p)) (e : ZMod p) :
    hits A (shift B e) (shift C e) = hits A B C := by
  unfold hits shift
  apply sum_congr rfl
  intro x _
  rw [sum_image (add_left_injective e).injOn]
  simp [← add_assoc]

lemma move (A B : Finset (ZMod p)) (ha : 0 < #A) (hb : 1 < #B) (hp : #A < p) :
    ∃ e, 0 < #(A ∩ shift B e) ∧ #(A ∩ shift B e) < #B := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hb
  by_contra! k
  have sub : A + ({0,y-x} : Finset (ZMod p)) ⊆ A := by
    intro z hz
    obtain ⟨a,ha',b,hb',rfl⟩ := mem_add.mp hz
    rcases mem_insert.mp hb' with rfl | h
    · simpa using ha'
    rw [mem_singleton.mp h]
    have hit : a ∈ shift B (a-x) := mem_image.mpr ⟨x,hx,by ring⟩
    have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := shift B (a-x)))
      (by rw [size]; exact k _ (card_pos.mpr ⟨a,mem_inter.mpr ⟨ha',hit⟩⟩))
    exact (mem_inter.mp (eq.symm ▸ (show a+(y-x) ∈ shift B (a-x) from
      mem_image.mpr ⟨y,hy,by ring⟩) : a+(y-x) ∈ A ∩ shift B (a-x))).1
  have w := (ZMod.cauchy_davenport (Fact.out : p.Prime) (card_pos.mp ha)
    (show ({0,y-x} : Finset (ZMod p)).Nonempty from ⟨0,by simp⟩)).trans (card_le_card sub)
  rw [card_pair (sub_ne_zero.mpr ne.symm).symm] at w
  omega

lemma smallStep (a b u c v h j : ℕ)
    (ih : h + v*(a+b) ≤ a*b + v*(c+v))
    (bound : j ≤ u*c) :
    h+j+(v+u)*((a+u)+(b+u)) ≤ (a+u)*(b+u)+(v+u)*(c+(v+u)) := by
  linarith only [ih, bound]

lemma largeStep (a b u c t h j : ℕ)
    (ih : h + (t)*((a+b+u)+u) ≤ (a+b+u)*u + (t)*(c+(t)))
    (bound : j ≤ a*b) :
    h+j+t*((a+u)+(b+u)) ≤ (a+u)*(b+u)+t*(c+t) := by
  linarith only [ih, bound]

lemma pollard (A B C : Finset (ZMod p)) (t : ℕ) (ha : t ≤ #A) (hb : t ≤ #B)
    (hp : #A + #B ≤ p) :
    hits A B C + t*(#A+#B) ≤ #A*#B + t*(#C+t) := by
  by_cases z : t = 0
  · simpa [z] using area A B C
  by_cases endCase : t = #B
  · rw [endCase]
    linarith only [strip A B C]
  obtain ⟨e, hu, hlt⟩ := move A B (by omega) (by omega) (by omega)
  let D := shift B e
  let E := shift C e
  have d : #D = #B := size B e
  have c : #E = #C := size C e
  have a := card_sdiff_add_card_inter A D
  have b := card_sdiff_add_card_inter D A
  rw [inter_comm D A] at b
  have l := card_union_add_card_inter A D
  change 0 < #(A ∩ D) at hu
  change #(A ∩ D) < #B at hlt
  have w : #(A ∪ D) = #(A \ D) + #(D \ A) + #(A ∩ D) := by omega
  have eq : hits A B C = hits A D E := (translate A B C e).symm
  rw [eq, splitHits, ← d, ← c, ← a, ← b]
  by_cases h : t ≤ #(A ∩ D)
  · have ih := pollard (A ∪ D) (A ∩ D) E t (by omega) h (by omega)
    rw [w] at ih
    exact largeStep _ _ _ _ _ _ _ ih (area _ _ _)
  · have ih := pollard (A \ D) (D \ A) E (t - #(A ∩ D)) (by omega) (by omega) (by omega)
    have v := smallStep _ _ _ _ _ _ _ ih (strip (A ∪ D) (A ∩ D) E)
    rw [Nat.sub_add_cancel (by omega : #(A ∩ D) ≤ t), add_comm (hits _ _ _)] at v
    exact v
termination_by #B
decreasing_by
  · exact hlt
  · change #(D \ A) < #B
    omega

lemma block (A B C : Finset (ZMod p)) (s : ℕ) (hp : 2*s ≤ p)
    (ha : #A = s) (hb : #B = s) (hc : #C = s) :
    #(accepted A B C) ≤ (3*s^2+3)/4 := by
  have eq : #(accepted A B C) = hits A B C := by
    unfold accepted hits
    rw [← Nat.cast_id #((A ×ˢ B).filter fun z => z.1 + z.2 ∈ C), ← sum_boole, sum_product]
  rw [eq, Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have r := pollard A B C (s/2) (by omega) (by omega) (by omega)
  rw [ha,hb,hc] at r
  rcases (show s = 2*(s/2) ∨ s = 2*(s/2)+1 by omega) with h | h
  · generalize s/2 = k at r h
    rw [h] at r ⊢
    linarith
  · generalize s/2 = k at r h
    rw [h] at r ⊢
    linarith

lemma triangle (n : ℕ) : 2 * (∑ i ∈ range n, i) + n = n*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; linarith

lemma rows (s t : ℕ) (f : ℕ → ℕ) (ht : t = s/2)
    (h : ∀ i < t, s+i ≤ f i+t)
    (g : ∀ i < s-t, s ≤ f (t+i)+i) :
    (3*s^2+3)/4 ≤ ∑ i ∈ range s, f i := by
  have l := sum_le_sum (s := range t) fun i hi => h i (mem_range.mp hi)
  have r := sum_le_sum (s := range (s-t)) fun i hi => g i (mem_range.mp hi)
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at l r
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at l
  have a := triangle t
  have b := triangle (s-t)
  have e : t+(s-t) = s := by omega
  have w := sum_range_add f t (s-t)
  rw [e] at w
  generalize s-t = m at r b e w
  have u : m = t ∨ m = t+1 := by omega
  rw [w]
  suffices 3*s^2+3 < 4*((∑ x ∈ range t, f x)+(∑ x ∈ range m, f (t+x)))+4 by omega
  rw [← e] at l r ⊢
  rcases u with rfl | rfl <;> linarith

lemma attained (s : ℕ) (hp : 2*s ≤ p) :
    ∃ A C : Finset (ZMod p), #A = s ∧ #C = s ∧ #(accepted A A C) = (3*s^2+3)/4 := by
  let t := s/2
  let A := (range s).image (fun i : ℕ => (i : ZMod p))
  let C := shift A (t : ZMod p)
  have inj : Set.InjOn (fun i : ℕ => (i : ZMod p)) ↑(range s) := by
    intro i hi j hj hij
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    have z := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (by omega : i < p),
      ZMod.val_natCast_of_lt (by omega : j < p)] at z
  have ca : #A = s := (card_image_of_injOn inj).trans (card_range s)
  have cc : #C = s := (size A _).trans ca
  refine ⟨A,C,ca,cc,le_antisymm (block A A C s hp ca ca cc) ?_⟩
  have eq : #(accepted A A C) = hits A A C := by
    unfold accepted hits
    rw [← Nat.cast_id #((A ×ˢ A).filter fun z => z.1 + z.2 ∈ C), ← sum_boole, sum_product]
  rw [eq]
  unfold hits
  rw [show A = _ from (rfl : A = (range s).image (fun i : ℕ => (i : ZMod p))), sum_image inj]
  have cm (i j : ℕ) (lo : t ≤ i+j) (hi : i+j < t+s) :
      (i : ZMod p) + (j : ZMod p) ∈ C := by
    refine mem_image.mpr ⟨↑(i+j-t), mem_image.mpr ⟨i+j-t, mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [← Nat.cast_add, Nat.sub_add_cancel lo, Nat.cast_add]
  apply rows s t _ rfl
  · intro i hi
    rw [sum_boole, Nat.cast_id]
    let Y := (range (s-(t-i))).image (fun a => a+(t-i))
    have hy : #Y = s-(t-i) :=
      (card_image_of_injective _ (add_left_injective (t-i))).trans (card_range _)
    have sub : Y ⊆ range s := by
      intro y h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have := mem_range.mp hx
      exact mem_range.mpr (by omega)
    have k : Y.image (fun j : ℕ => (j : ZMod p)) ⊆ A.filter (fun y => (i : ZMod p)+y ∈ C) := by
      intro y h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_image.mpr ⟨j,sub hj,rfl⟩, ?_⟩
      have js := mem_range.mp (sub hj)
      obtain ⟨a,_,rfl⟩ := mem_image.mp hj
      exact cm _ _ (by omega) (by omega)
    have q := card_le_card k
    rw [card_image_of_injOn (inj.mono (show (Y : Set ℕ) ⊆ ↑(range s) from sub)), hy] at q
    change s+i ≤ #(A.filter (fun y => (i : ZMod p)+y ∈ C))+t
    unfold t at *
    omega
  · intro i hi
    rw [sum_boole, Nat.cast_id]
    have sub : range (s-i) ⊆ range s := range_mono (Nat.sub_le _ _)
    have k : (range (s-i)).image (fun j : ℕ => (j : ZMod p)) ⊆
        A.filter (fun y => ((↑(t+i) : ZMod p)+y) ∈ C) := by
      intro y h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_image.mpr ⟨j,sub hj,rfl⟩,cm _ _ (by omega) (by omega)⟩
    have q := card_le_card k
    rw [card_image_of_injOn (inj.mono (show (range (s-i) : Set ℕ) ⊆ ↑(range s) from sub)),
      card_range] at q
    exact (Nat.sub_le_iff_le_add.mp q)

end OMA.P_mo_432324

open OMA.P_mo_432324 OMA.S_mo_432324 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_432324.main := by
  intro p _ k s hp
  constructor
  · intro A B C ha hb hc
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _i : Fin k, ((3*s^2+3)/4) := by
        apply prod_le_prod'
        intro i _
        rw [Fintype.card_coe]
        exact block _ _ _ _ hp (ha i) (hb i) (hc i)
      _ = _ := by simp
  · obtain ⟨A,C,a,c,h⟩ := attained s hp
    exact ⟨A,A,C,a,a,c,by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, h]⟩
