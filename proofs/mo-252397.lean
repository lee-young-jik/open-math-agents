import OMAStatements.S_mo_252397
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.P_mo_252397
open Finset Real OMA.S_mo_252397
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

omit [Nonempty A] in
lemma size (T : A × A → A) (f : A × A → A)
    (uniq : ∀ z a, ∃! w, T w = z ∧ f w = a) (z : A) :
    #(level T z) = Fintype.card A := by
  rw [← card_univ]
  apply card_bij (fun w _ => f w)
  · exact fun _ _ => mem_univ _
  · intro w hw u hu e
    exact (uniq z (f u)).unique ⟨(mem_filter.mp hw).2,e⟩ ⟨(mem_filter.mp hu).2,rfl⟩
  · intro a _
    obtain ⟨w,⟨h,j⟩,_⟩ := uniq z a
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩,j⟩

omit [Nonempty A] in
lemma fstSize (z : A) : #(level Prod.fst z) = Fintype.card A := by
  apply size _ Prod.snd
  exact fun a b => ⟨(a,b),⟨rfl,rfl⟩,fun _ h => Prod.ext h.1 h.2⟩

omit [Nonempty A] in
lemma sndSize (z : A) : #(level Prod.snd z) = Fintype.card A := by
  apply size _ Prod.fst
  exact fun a b => ⟨(b,a),⟨rfl,rfl⟩,fun _ h => Prod.ext h.2 h.1⟩

lemma score {B : Type} [DecidableEq B] (T : A × A → A) (f : A × A → B)
    (z : A) (sz : #(level T z) = Fintype.card A) (r : ℝ)
    (ratio : ∀ w ∈ level T z,
      (#((level T z).filter fun v => f v = f w) : ℝ) * Fintype.card (A × A) /
      ((#(level T z) : ℝ) * #(univ.filter fun v => f v = f w)) = r) :
    spec T f z = log r := by
  have pos : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  unfold spec
  rw [sum_congr rfl (fun w hw => congrArg log (ratio w hw)),sum_const,nsmul_eq_mul,sz]
  exact mul_div_cancel_left₀ _ pos

lemma zero (T f : A × A → A) (sz : ∀ z, #(level T z) = Fintype.card A)
    (prior : ∀ z, #(level f z) = Fintype.card A)
    (inj : ∀ u w, T u = T w → f u = f w → u = w) : spec T f = fun _ => 0 := by
  funext z
  rw [← log_one]
  apply score T f z (sz z)
  intro w hw
  have one : ((level T z).filter fun v => f v = f w) = {w} := by
    ext v
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => inj _ _ ((mem_filter.mp h.1).2.trans (mem_filter.mp hw).2.symm) h.2,
      fun h => h.symm ▸ (show w ∈ level T z ∧ f w = f w from ⟨hw,rfl⟩)⟩
  have p : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [one,card_singleton,sz,Fintype.card_prod,show #(univ.filter fun v => f v = f w) = _ from prior (f w)]
  push_cast
  field_simp

lemma joint (T : A × A → A) (sz : ∀ z, #(level T z) = Fintype.card A) :
    spec T id = fun _ => log (Fintype.card A) := by
  funext z
  apply score T id z (sz z)
  intro w hw
  have p : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [sz,Fintype.card_prod]
  field_simp
  congr 2
  ext v
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right,fun h => ⟨h.symm ▸ hw,h⟩⟩

lemma selfScore : spec (Prod.fst : A × A → A) Prod.fst =
    fun _ => log (Fintype.card A) := by
  funext z
  apply score _ _ z (fstSize z)
  intro w hw
  have eq : ((level Prod.fst z).filter fun v : A × A => v.1 = w.1) = level Prod.fst z :=
    filter_true_of_mem fun _ h => (mem_filter.mp h).2.trans (mem_filter.mp hw).2.symm
  have p : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [eq,fstSize,Fintype.card_prod,show #(univ.filter fun v : A × A => v.1 = w.1) = _ from fstSize w.1]
  push_cast
  field_simp

omit [DecidableEq A] in
lemma mean (T : A × A → A) (c : ℝ) : avg T (fun _ => c) = c := by
  unfold avg
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_pos.ne')

lemma result (op : A → A → A) (h : crossing op) :
    pid (fun w : A × A => op w.1 w.2) = (0,0,0,log (Fintype.card A)) := by
  let T := fun w : A × A => op w.1 w.2
  have pair (z a : A) : ∃! w, T w = z ∧ w.2 = a := by
    refine ⟨(op z a,a),⟨h.2.1 _ _,rfl⟩,?_⟩
    rintro ⟨x,y⟩ ⟨e,k⟩
    change op x y = z at e
    change y = a at k
    subst a z
    rw [h.2.1]
  have sz := size T Prod.snd pair
  have l := zero T Prod.fst sz fstSize (by
    rintro ⟨x,y⟩ ⟨a,b⟩ e j
    change x = a at j
    subst a
    exact Prod.ext rfl ((h.2.2.2 x).1 e))
  have r := zero T Prod.snd sz sndSize (fun u w e j =>
    (pair (T w) w.2).unique ⟨e,j⟩ ⟨rfl,rfl⟩)
  change pid T = _
  simp only [pid,l,r,joint T sz,min_self,mean,sub_zero,add_zero]

lemma restored : pid (Prod.fst : A × A → A) = (0,log (Fintype.card A),0,0) := by
  have r := zero (Prod.fst : A × A → A) Prod.snd fstSize sndSize (fun _ _ e j => Prod.ext e j)
  have nn : 0 ≤ log (Fintype.card A) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  simp only [pid,selfScore,r,joint Prod.fst fstSize,min_eq_right nn,mean,sub_self,sub_zero,add_zero]

end OMA.P_mo_252397

open OMA.S_mo_252397 OMA.P_mo_252397 in
theorem OMA.solution : type_of% @OMA.S_mo_252397.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro A _ _ _ op h
    refine ⟨fun w => Prod.ext (h.2.1 _ _) rfl,result op h,?_⟩
    simp only [h.2.1]
    exact restored
  · unfold crossing Function.Bijective Function.Injective Function.Surjective
    decide
  · exact fun h => (by decide : ((1,2) : Fin 3 × Fin 3) ≠ (2,1)) (h (by decide))
  · unfold Function.Injective
    decide
