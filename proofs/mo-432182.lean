import OMAStatements.S_mo_432182
import Mathlib.Tactic.FieldSimp

namespace OMA.P_mo_432182
open Classical OMA.S_mo_432182
noncomputable section

variable {G H K : Type} [Group G] [Group H] [Group K]

def fiber (f : G →* H) (y : f.range) : f.ker ≃ {x : G // f x = y.val} :=
  let a := (MonoidHom.mem_range.mp y.property).choose
  have ha : f a = y.val := (MonoidHom.mem_range.mp y.property).choose_spec
  { toFun := fun k => ⟨a * k.val, by rw [map_mul, ha, MonoidHom.mem_ker.mp k.property, mul_one]⟩
    invFun := fun x => ⟨a⁻¹ * x.val, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ha, x.property, inv_mul_cancel]⟩
    left_inv := fun k => Subtype.ext (inv_mul_cancel_left a k.val)
    right_inv := fun x => Subtype.ext (mul_inv_cancel_left a x.val) }

lemma card [Fintype G] [Fintype H] (f : G →* H) :
    Fintype.card G = Fintype.card f.range * Fintype.card f.ker := by
  let e : G ≃ Σ y : f.range, {x : G // f x = y.val} :=
    { toFun := fun x => ⟨⟨f x, x, rfl⟩, x, rfl⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨y, hy⟩, x, hx⟩
        change f x = y at hx
        subst y
        rfl }
  rw [Fintype.card_congr (e.trans ((Equiv.sigmaCongrRight fun y =>
    (fiber f y).symm).trans (Equiv.sigmaEquivProd _ _))), Fintype.card_prod]

lemma uniformPP (A : Type) [Fintype A] [Nonempty A] : pp (uniform A) = Fintype.card A := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold pp uniform
  rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_mul_natCast (by positivity),
    inv_mul_cancel₀ h, Real.rpow_one, inv_inv]

lemma count [Fintype G] [Fintype H] (f : G →* H) : loss f = Fintype.card f.ker := by
  have c : (Fintype.card G : ℝ) = (Fintype.card f.range : ℝ) * Fintype.card f.ker := by
    exact_mod_cast card f
  have t : output f = uniform f.range := by
    funext y
    unfold output uniform
    rw [← Fintype.card_congr (fiber f y), c]
    have hk : (Fintype.card f.ker : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [div_mul_eq_div_div_swap, div_self hk, one_div]
  unfold loss
  rw [t, uniformPP, uniformPP, c, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

end
end OMA.P_mo_432182

open Classical OMA.P_mo_432182 OMA.S_mo_432182 in
theorem OMA.solution : type_of% @OMA.S_mo_432182.main := by
  intro G H K _ _ _ _ _ _ f g
  let B := (g.ker ⊓ f.range : Subgroup H)
  let j : f.ker →* (g.comp f).ker :=
    { toFun := fun x => ⟨x.val, by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp x.property, map_one]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let q : (g.comp f).ker →* B :=
    { toFun := fun x => ⟨f x.val, x.property, x.val, rfl⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x.val y.val) }
  have inj : Function.Injective j := fun _ _ e => Subtype.ext (congrArg (fun u : (g.comp f).ker => u.val) e)
  have sur : Function.Surjective q := by
    rintro ⟨y, hy, x, rfl⟩
    exact ⟨⟨x, hy⟩, rfl⟩
  have ex : j.range = q.ker := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp a.property))
    · intro h
      exact ⟨⟨x.val, MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp h))⟩, rfl⟩
  have size : loss (g.comp f) = loss f * (Fintype.card B : ℝ) := by
    rw [count, count]
    have a : Fintype.card q.range = Fintype.card B :=
      Fintype.card_congr (Equiv.ofBijective Subtype.val
        ⟨Subtype.val_injective, fun b => ⟨⟨b, sur b⟩, rfl⟩⟩)
    have b : Fintype.card q.ker = Fintype.card f.ker := by
      exact Fintype.card_congr ((Equiv.subtypeEquivRight (fun x => show x ∈ q.ker ↔ x ∈ j.range by rw [ex])).trans
        (Equiv.ofInjective j inj).symm)
    have t : Fintype.card (g.comp f).ker = Fintype.card B * Fintype.card f.ker := by
      refine (card q).trans (congrArg₂ Nat.mul ?_ ?_)
      · convert! a using 1; congr 1; apply Subsingleton.elim
      · convert! b using 1; congr 1; apply Subsingleton.elim
    rw [t, Nat.cast_mul, mul_comm]
  refine ⟨fun y => ⟨fiber f y, fun a b => (mul_assoc _ a.val b.val).symm⟩, count f,
    ⟨j, q, fun _ => rfl, fun _ => rfl, inj, sur, ex⟩, size, ?_⟩
  intro h
  have he : B = g.ker := inf_eq_left.mpr fun y _ => h y
  rw [size, he, count g]
  congr 3; apply Subsingleton.elim
