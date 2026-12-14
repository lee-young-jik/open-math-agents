import OMAStatements.S_mo_272717

open OMA.S_mo_272717 MeasureTheory

private def smallClass : Family := {g | ∃ L : Set ℕ, L.Finite ∧ g = fun _ => L}

private def agreement (B A : Bits) : Set ℕ := {n | prefixBits B n = prefixBits A n}

private def largeClass : Family := smallClass ∪ agreement '' {B | Primrec B}

private lemma prefixPR {B : Bits} (h : Primrec B) : Primrec (prefixBits B) :=
  Primrec.list_map (g := fun _ i => B i) Primrec.list_range (h.comp Primrec.snd).to₂

private lemma transfer {B A : Bits} (h : reduces B A) (ha : Primrec A) : Primrec B := by
  obtain ⟨f, ⟨u,t,hu,ht,e⟩,rfl⟩ := h
  exact (ht.comp Primrec.id ((prefixPR ha).comp hu)).of_eq fun n => (e A n).symm

private lemma finiteTest (g) (h : g ∈ smallClass) :
    ∃ f, uniformTest f ∧ ∀ A, g A = {n | f A n = true} := by
  obtain ⟨L,hL,rfl⟩ := h
  let l := hL.toFinset.toList
  have p : PrimrecPred fun n => n ∈ l := by
    apply ((Primrec.eq.exists_mem_list).comp (Primrec.const l) Primrec.id).of_eq
    intro n
    simp
  refine ⟨fun _ n => decide (n ∈ l), ⟨fun _ => 0, fun n _ => decide (n ∈ l),
    Primrec.const _, (p.decide.comp Primrec.fst).to₂, fun _ _ => rfl⟩, ?_⟩
  intro A
  ext n
  simp [l]

private lemma memSmall (A : Bits) (L : Set ℕ) :
    L ∈ langs smallClass A ↔ L.Finite := by
  constructor
  · rintro ⟨g,⟨S,hS,rfl⟩,rfl⟩
    exact hS
  · exact fun h => ⟨fun _ => L,⟨L,h,rfl⟩,rfl⟩

private lemma finiteAgreement {B A : Bits} (h : B ≠ A) : (agreement B A).Finite := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine (Set.finite_Iic i).subset ?_
  intro n hn
  by_contra hh
  have hin : i < n := lt_of_not_ge hh
  change (List.range n).map B = (List.range n).map A at hn
  exact hi (List.map_inj_left.mp hn i (List.mem_range.mpr hin))

private lemma memLarge (A : Bits) (L : Set ℕ) :
    L ∈ langs largeClass A ↔ L.Finite ∨ (Primrec A ∧ L = Set.univ) := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    rcases hg with h|⟨B,hB,rfl⟩
    · exact Or.inl ((memSmall A _).mp ⟨g,h,rfl⟩)
    by_cases e : B = A
    · subst B
      exact Or.inr ⟨hB, by ext n; simp [agreement]⟩
    · exact Or.inl (finiteAgreement e)
  · rintro (h|⟨h,rfl⟩)
    · exact ⟨fun _ => L, Or.inl ⟨L,h,rfl⟩, rfl⟩
    · exact ⟨agreement A, Or.inr ⟨A,h,rfl⟩, by ext n; simp [agreement]⟩

private lemma countPR : {A : Bits | Primrec A}.Countable := by
  let f : {A : Bits // Primrec A} → {g : ℕ → ℕ // Computable g} :=
    fun A => ⟨fun i => Encodable.encode (A.val i), (Primrec.encode.comp A.property).to_comp⟩
  have inj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    funext i
    exact Encodable.encode_injective (congrFun (congrArg Subtype.val h) i)
  exact Set.countable_coe_iff.mp (Function.Injective.countable inj)

theorem OMA.solution : type_of% @OMA.S_mo_272717.main := by
  have sm : acceptable smallClass := by
    refine ⟨finiteTest, ?_, ?_⟩
    · intro A e L
      rw [memSmall, memSmall, Set.finite_image_iff e.injective.injOn]
    · intro A B _ _
      ext L
      rw [memSmall, memSmall]
  have lg : acceptable largeClass := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rcases hg with h|⟨B,hB,rfl⟩
      · exact finiteTest _ h
      refine ⟨fun A n => decide (prefixBits B n = prefixBits A n),
        ⟨id, fun n s => decide (prefixBits B n = s), Primrec.id,
        (Primrec.eq.comp ((prefixPR hB).comp Primrec.fst) Primrec.snd).decide.to₂,
        fun _ _ => rfl⟩, ?_⟩
      intro A
      ext n
      simp [agreement]
    · intro A e L
      have eq : e '' L = Set.univ ↔ L = Set.univ := by
        have u : e '' (Set.univ : Set ℕ) = Set.univ := by rw [Set.image_univ, e.surjective.range_eq]
        exact ⟨fun h => Set.image_injective.mpr e.injective (h.trans u.symm), fun h => h.symm ▸ u⟩
      rw [memLarge, memLarge, Set.finite_image_iff e.injective.injOn, eq]
    · intro A B h g
      ext L
      rw [memLarge, memLarge, show Primrec A ↔ Primrec B from ⟨transfer h, transfer g⟩]
  have count : {A | ¬ langs largeClass A ⊆ langs smallClass A}.Countable := by
    apply countPR.mono
    intro A h
    by_contra hA
    apply h
    intro L hL
    exact (memSmall A L).mpr (((memLarge A L).mp hL).resolve_right fun u => hA u.1)
  refine ⟨largeClass, smallClass, lg, sm, count, ?_, ?_⟩
  · intro μ _ _
    exact ae_iff.mpr (count.measure_zero μ)
  · intro h
    have u := h ((memLarge _ Set.univ).mpr (Or.inr ⟨Primrec.const _, rfl⟩))
    exact Set.infinite_univ ((memSmall _ _).mp u)
