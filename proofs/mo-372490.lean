import OMAStatements.S_mo_372490
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace OMA.P_mo_372490
open Topology CWComplex OMA.S_mo_372490

lemma acts_iff {I J : Type} (M : Matrix I J ℤ) :
    acts M ↔ ∀ j, {i | M i j ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨T,h,_⟩ j
    apply (T (Finsupp.single j 1)).hasFiniteSupport.subset
    intro i hi
    exact fun e => hi ((h i j).symm.trans e)
  · intro h
    let col (j : J) := Finsupp.ofSupportFinite (fun i => M i j) (h j)
    let T := Finsupp.lift (I →₀ ℤ) ℤ J col
    have ht (i j) : T (Finsupp.single j 1) i = M i j := by
      unfold T
      rw [Finsupp.lift_apply,Finsupp.sum_single_index (by simp),one_smul]
      exact congrFun Finsupp.ofSupportFinite_coe i
    refine ⟨T,ht,?_⟩
    intro U hu
    apply Finsupp.lhom_ext
    intro j b
    have eq : U (Finsupp.single j 1) = T (Finsupp.single j 1) :=
      Finsupp.ext (fun i => (hu i j).trans (ht i j).symm)
    have e : Finsupp.single j b = b • (Finsupp.single j 1 : J →₀ ℤ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,eq]

variable {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] (n : ℕ)

lemma entries (i : cell C n) (j : cell C (n+1)) :
    (incidence C n i j = 1 ↔ touches C n i j) ∧
    (incidence C n i j = 0 ↔ ¬ touches C n i j) := by
  classical
  by_cases h : touches C n i j <;> simp [incidence,h]

lemma meets [T2Space X] (i : cell C n) (j : cell C (n+1)) :
    touches C n i j ↔ (openCell n i ∩ closure (openCell (n+1) j)).Nonempty := by
  rw [closure_openCell_eq_closedCell,← cellFrontier_union_openCell_eq_closedCell]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,Or.inl h⟩
  · rintro ⟨x,hx,h | h⟩
    · exact ⟨x,hx,h⟩
    · have eq := eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨x,hx,h⟩)
      exact (Nat.ne_of_lt (Nat.lt_succ_self n) (congrArg Sigma.fst eq)).elim

lemma columns (j : cell C (n+1)) : {i | incidence C n i j ≠ 0}.Finite := by
  obtain ⟨I,h⟩ := cellFrontier_subset_finite_openCell (n+1) j
  apply (I n).finite_toSet.subset
  intro i hi
  have t : touches C n i j := by
    by_contra neg
    exact hi ((entries C n i j).2.mpr neg)
  obtain ⟨x,hx,hj⟩ := t
  have u := h hj
  simp only [Set.mem_iUnion] at u
  obtain ⟨m,_,l,hl,hm⟩ := u
  have eq := eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨x,hx,hm⟩)
  cases eq
  exact hl

lemma parity : ∀ a b c d : Bit, cancels a b c d ↔ a+b+c+d = 1 := by
  unfold cancels
  decide +kernel

lemma evalEq {E : Type} (L : ((E →₀ Bit) × Bit) →ₗ[Bit] Bit) (u : L (0,1) = 1)
    (s : E → Bit) (v : ∀ e, L (Finsupp.single e 1,0) = s e) (q : Diamond E) :
    L (equation q) = 0 ↔ cancels (s q.1) (s q.2.1) (s q.2.2.1) (s q.2.2.2) := by
  have e : equation q = ((Finsupp.single q.1 1,0) + (Finsupp.single q.2.1 1,0) +
      (Finsupp.single q.2.2.1 1,0) + (Finsupp.single q.2.2.2 1,0) + (0,1) :
      (E →₀ Bit) × Bit) := by simp [equation,Prod.mk_add_mk]
  have one : ∀ x : Bit, x+1 = 0 ↔ x = 1 := by decide
  rw [e,map_add,map_add,map_add,map_add,u,v,v,v,v,one,parity]

lemma signing (E : Type) (D : Set (Diamond E)) :
    (∃ s : E → Bit, ∀ q ∈ D, cancels (s q.1) (s q.2.1) (s q.2.2.1) (s q.2.2.2)) ↔
      ((0,1) : (E →₀ Bit) × Bit) ∉ Submodule.span Bit (equation '' D) := by
  classical
  constructor
  · rintro ⟨s,h⟩
    let L := (Finsupp.lift Bit Bit E s).coprod (LinearMap.id : Bit →ₗ[Bit] Bit)
    have u : L (0,1) = 1 := by simp [L]
    have v (e) : L (Finsupp.single e 1,0) = s e := by
      simp [L,Finsupp.lift_apply]
    have sub : Submodule.span Bit (equation '' D) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      exact LinearMap.mem_ker.mpr ((evalEq L u s v q).mpr (h q hq))
    exact fun bad => one_ne_zero (u.symm.trans (LinearMap.mem_ker.mp (sub bad)))
  · intro no
    let P := Submodule.span Bit (equation '' D)
    obtain ⟨L,hL,u⟩ := LinearMap.exists_extend_of_notMem
      (K := Bit) (V := (E →₀ Bit) × Bit) (V' := Bit) (p := P) (v := (0,1)) (0 : ↥P →ₗ[Bit] Bit) no (1 : Bit)
    let s := fun e => L (Finsupp.single e 1,0)
    refine ⟨s,fun q hq => (evalEq L u s (fun _ => rfl) q).mp ?_⟩
    have t : equation q ∈ P := Submodule.subset_span (Set.mem_image_of_mem _ hq)
    exact LinearMap.congr_fun hL ⟨_,t⟩

end OMA.P_mo_372490

open OMA.P_mo_372490 OMA.S_mo_372490 in
theorem OMA.solution : type_of% @OMA.S_mo_372490.main := by
  refine ⟨?_,parity,by unfold cancels; decide,signing⟩
  intro X _ _ C _ n
  refine ⟨fun i j => ⟨(entries C n i j).1.trans (meets C n i j),(entries C n i j).2⟩,
    columns C n,(acts_iff _).mpr (columns C n),?_⟩
  rw [acts_iff]
  simp only [Matrix.transpose_apply,Ne,(entries C n _ _).2,not_not]
