import OMAStatements.S_mo_483788
import Mathlib.Data.Fin.VecNotation

namespace OMA.P_mo_483788
open OMA.S_mo_483788
variable {V W : Type} {G : V → V → Prop} {H : W → W → Prop}

def liftPair (a b : V ≃ W) : (V × Bool) ≃ (W × Bool) where
  toFun x := (if x.2 then b x.1 else a x.1,x.2)
  invFun x := (if x.2 then b.symm x.1 else a.symm x.1,x.2)
  left_inv := by rintro ⟨x,_ | _⟩ <;> simp
  right_inv := by rintro ⟨x,_ | _⟩ <;> simp

lemma liftEdges (a b : V ≃ W) (h : ∀ x y, G x y ↔ H (a x) (b y)) :
    ∀ x y, adc G x y ↔ adc H (liftPair a b x) (liftPair a b y) := by
  rintro ⟨x,_ | _⟩ ⟨y,_ | _⟩ <;> simp [adc,liftPair,h]

/-- Retain the map on nonisolated copies, then match unused vertices
within this part. An arbitrary isomorphism may mix isolated copies. -/
lemma align [Fintype V] [Fintype W] (e : (V × Bool) ≃ (W × Bool))
    (i : Bool) (P : V → Prop) (Q : W → Prop)
    (h : ∀ z, (z.2 = i ∧ P z.1) ↔ ((e z).2 = i ∧ Q (e z).1)) :
    ∃ a : V ≃ W, (∀ x, P x → e (x,i) = (a x,i)) ∧ (∀ x, P x ↔ Q (a x)) := by
  classical
  have f (x : V) (hx : P x) := (h (x,i)).mp ⟨rfl,hx⟩
  have g (y : W) (hy : Q y) : (e.symm (y,i)).2 = i ∧ P (e.symm (y,i)).1 :=
    (h _).mpr (by rw [e.apply_symm_apply]; exact ⟨rfl,hy⟩)
  let a : Subtype P ≃ Subtype Q :=
    { toFun := fun x => ⟨(e (x.val,i)).1,(f _ x.property).2⟩
      invFun := fun y => ⟨(e.symm (y.val,i)).1,(g _ y.property).2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change (e.symm ((e (x.val,i)).1,i)).1 = x.val
        rw [show ((e (x.val,i)).1,i) = e (x.val,i) from Prod.ext rfl (f _ x.property).1.symm,
          e.symm_apply_apply]
      right_inv := by
        intro y
        apply Subtype.ext
        change (e ((e.symm (y.val,i)).1,i)).1 = y.val
        rw [show ((e.symm (y.val,i)).1,i) = e.symm (y.val,i) from Prod.ext rfl (g _ y.property).1.symm,
          e.apply_symm_apply] }
  have sz : Fintype.card V = Fintype.card W := by
    have k := Fintype.card_congr e
    simp only [Fintype.card_prod,Fintype.card_bool] at k
    omega
  let b : {x // ¬ P x} ≃ {y // ¬ Q y} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,sz,Fintype.card_congr a])
  let t := (Equiv.sumCompl P).symm.trans ((a.sumCongr b).trans (Equiv.sumCompl Q))
  have yes (x) (hx : P x) : t x = (a ⟨x,hx⟩).val := by
    simp [t,Equiv.sumCompl_symm_apply_of_pos hx]
  refine ⟨t,fun x hx => Prod.ext ?_ (f _ hx).1,?_⟩
  · exact (yes x hx).symm
  · intro x
    by_cases hx : P x
    · rw [yes x hx]
      exact iff_of_true hx (a ⟨x,hx⟩).property
    · have no : t x = (b ⟨x,hx⟩).val := by simp [t,Equiv.sumCompl_symm_apply_of_neg hx]
      rw [no]
      exact iff_of_false hx (b ⟨x,hx⟩).property

lemma splitIso [Fintype V] [Fintype W] : iso (adc G) (adc H) ↔ tf G H := by
  constructor
  · rintro ⟨e,h⟩
    have left (z : V × Bool) :
        (z.2 = false ∧ ∃ y, G z.1 y) ↔ ((e z).2 = false ∧ ∃ y, H (e z).1 y) := by
      constructor
      · rintro ⟨p,y,w⟩
        have j := (h z (y,true)).mp ⟨p,rfl,w⟩
        exact ⟨j.1,_,j.2.2⟩
      · rintro ⟨p,y,w⟩
        have j := (h z (e.symm (y,true))).mpr (by rw [e.apply_symm_apply];exact ⟨p,rfl,w⟩)
        exact ⟨j.1,_,j.2.2⟩
    have right (z : V × Bool) :
        (z.2 = true ∧ ∃ x, G x z.1) ↔ ((e z).2 = true ∧ ∃ x, H x (e z).1) := by
      constructor
      · rintro ⟨p,x,w⟩
        have j := (h (x,false) z).mp ⟨rfl,p,w⟩
        exact ⟨j.2.1,_,j.2.2⟩
      · rintro ⟨p,x,w⟩
        have j := (h (e.symm (x,false)) z).mpr (by rw [e.apply_symm_apply];exact ⟨rfl,p,w⟩)
        exact ⟨j.2.1,_,j.2.2⟩
    obtain ⟨a,ha,sa⟩ := align e false (fun x => ∃ y, G x y) (fun x => ∃ y, H x y) left
    obtain ⟨b,hb,sb⟩ := align e true (fun y => ∃ x, G x y) (fun y => ∃ x, H x y) right
    refine ⟨a,b,fun x y => ?_⟩
    have aux (u : ∃ t, G x t) (v : ∃ t, G t y) : G x y ↔ H (a x) (b y) := by
      have k := h (x,false) (y,true)
      rw [ha x u,hb y v] at k
      simpa [adc] using k
    exact ⟨fun w => (aux ⟨y,w⟩ ⟨x,w⟩).mp w,
      fun w => (aux ((sa x).mpr ⟨_,w⟩) ((sb y).mpr ⟨_,w⟩)).mpr w⟩
  · rintro ⟨a,b,h⟩
    exact ⟨liftPair a b,liftEdges a b h⟩

lemma recover : paired G H ↔ iso G H := by
  constructor
  · rintro ⟨e,side,swap,adj⟩
    let f := fun x => (e (x,false)).1
    have l (x) : e (x,false) = (f x,false) := Prod.ext rfl (side _)
    have r (x) : e (x,true) = (f x,true) := by
      have k := swap (x,false)
      rw [l] at k
      exact k
    have bij : Function.Bijective f := by
      constructor
      · intro x y h
        have k := l x
        rw [h,← l] at k
        exact congrArg Prod.fst (e.injective k)
      · intro y
        obtain ⟨⟨x,b⟩,h⟩ := e.surjective (y,false)
        have j := side (x,b)
        rw [h] at j
        change false = b at j
        subst b
        exact ⟨x,congrArg Prod.fst h⟩
    refine ⟨Equiv.ofBijective f bij,fun x y => ?_⟩
    have k := adj (x,false) (y,true)
    rw [l,r] at k
    simpa [adc] using k
  · rintro ⟨e,h⟩
    exact ⟨liftPair e e,fun _ => rfl,by rintro ⟨x,_ | _⟩ <;> rfl,liftEdges e e h⟩

def two : Four → Four := ![1,0,3,2]
def four : Four → Four := ![1,2,3,0]
set_option maxHeartbeats 1000000 in
lemma check4 : ∀ a b c d : Four, let p : Four → Four := ![a,b,c,d]
    (∀ x, p x ≠ x) → (∀ x y, p x = p y → x = y) →
    (∀ i, (p (p i) = i ↔ p (p 0) = 0)) ∧
    ∃ u v w : Four, let e : Four → Four := ![0,u,v,w]
      (∀ x y, e x = e y → x = y) ∧
      ∀ x, p (e x) = e (if p (p 0) = 0 then two x else four x) := by
  decide +kernel

lemma classify (p : Equiv.Perm Four) (h : free p) :
    (∀ i, (p (p i) = i ↔ p (p 0) = 0)) ∧
      ∃ e : Equiv.Perm Four, ∀ x, p (e x) = e (if p (p 0) = 0 then two x else four x) := by
  have k := check4 (p 0) (p 1) (p 2) (p 3)
  have eq : ![p 0,p 1,p 2,p 3] = (p : Four → Four) := by
    funext i
    exact (show ∀ j : Four, ![p 0,p 1,p 2,p 3] j = p j from
      fun j => by
        refine Fin.cases rfl (fun j => ?_) j
        refine Fin.cases rfl (fun j => ?_) j
        refine Fin.cases rfl (fun j => ?_) j
        exact Fin.cases rfl (fun i => Fin.elim0 i) j) i
  rw [eq] at k
  obtain ⟨l,u,v,w,inj,comm⟩ := k h (fun _ _ hxy => p.injective hxy)
  exact ⟨l,Equiv.ofBijective ![0,u,v,w]
    (Finite.injective_iff_bijective.mp (fun {_ _} => inj _ _)),comm⟩

lemma bit (p q : Equiv.Perm Four) (hp : free p) (hq : free q) :
    iso (dig p) (dig q) ↔ (back p ↔ back q) := by
  obtain ⟨_,a,ha⟩ := classify p hp
  obtain ⟨allq,b,hb⟩ := classify q hq
  constructor
  · rintro ⟨e,h⟩
    have eq (x) : q (e x) = e (p x) := (h x (p x)).mp rfl
    unfold back
    rw [← allq (e 0),eq,eq,e.injective.eq_iff]
  · intro k
    unfold back at k
    let e := a.symm.trans b
    refine ⟨e,fun x y => ?_⟩
    have j : q (e x) = e (p x) := by
      obtain ⟨i,rfl⟩ := a.surjective x
      simp only [e,Equiv.trans_apply,a.symm_apply_apply,ha,hb,k]
    unfold dig
    rw [j,e.injective.eq_iff]

end OMA.P_mo_483788

open OMA.P_mo_483788 OMA.S_mo_483788 in
theorem OMA.solution : type_of% @OMA.S_mo_483788.main := by
  refine ⟨?_,fun _ _ _ _ _ _ => splitIso,fun _ _ _ _ => recover,?_,?_⟩
  · intro V G
    funext x y
    simp [adc,arcProduct,and_comm,and_left_comm]
  · intro p q hp hq
    refine ⟨splitIso.mpr ⟨Equiv.refl _,p.symm.trans q,?_⟩,bit p q hp hq⟩
    intro x y
    change p x = y ↔ q x = q (p.symm y)
    rw [q.injective.eq_iff,Equiv.eq_symm_apply]
  · have a : Function.Injective two := by unfold Function.Injective; decide
    have b : Function.Injective four := by unfold Function.Injective; decide
    refine ⟨Equiv.ofBijective two (Finite.injective_iff_bijective.mp a),
      Equiv.ofBijective four (Finite.injective_iff_bijective.mp b),?_,?_,?_,?_⟩
    · exact (by decide : ∀ x, two x ≠ x)
    · exact (by decide : ∀ x, four x ≠ x)
    · change two (two 0) = 0; decide
    · exact (by decide : four (four 0) ≠ 0)
