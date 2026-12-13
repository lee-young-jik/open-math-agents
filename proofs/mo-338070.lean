import OMAStatements.S_mo_338070

namespace OMA.P_mo_338070
open Set Function OMA.S_mo_338070
open scoped unitInterval

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  {p : E → X}

-- Local injectivity removes the diagonal as an open part of the coincidence locus.
lemma closedPairs (hp : IsCoveringMap p) (f : C(I, E)) (hf : Injective f) :
    IsClosed {z : I × I | z.1 < z.2 ∧ p (f z.1) = p (f z.2)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨a,b⟩ h
  rcases lt_trichotomy a b with hab | rfl | hab
  · have ho := isClosed_eq (hp.continuous.comp (f.continuous.comp
      (continuous_fst : Continuous (Prod.fst : I × I → I))))
      (hp.continuous.comp (f.continuous.comp continuous_snd))
    refine ⟨_,?_,ho.isOpen_compl,fun e => h ⟨hab,e⟩⟩
    exact fun _ hz h' => hz h'.2
  · obtain ⟨U,ho,hu,hi⟩ := hp.isLocalHomeomorph.isLocallyInjective (f a)
    have o := ho.preimage f.continuous
    refine ⟨_,?_,o.prod o,hu,hu⟩
    exact fun z hz h' => h'.1.ne (hf (hi hz.1 hz.2 h'.2))
  · have ho : IsOpen {z : I × I | z.2 < z.1} := isOpen_lt continuous_snd continuous_fst
    refine ⟨_,?_,ho,hab⟩
    exact fun _ hz h' => (not_lt_of_ge (le_of_lt hz)) h'.1

omit [T2Space X] in
lemma closes (hp : IsCoveringMap p) (g : C(I, E))
    (h : ((⟨p,hp.continuous⟩ : C(E,X)).comp g).HomotopicRel
      (.const I (p (g 0))) {0,1}) : g 0 = g 1 := by
  have eq := hp.liftPath_apply_one_eq_of_homotopicRel h (g 0) rfl rfl
  have hl : g = hp.liftPath ((⟨p,hp.continuous⟩ : C(E,X)).comp g) (g 0) rfl :=
    (hp.eq_liftPath_iff' _).mpr ⟨rfl,rfl⟩
  have hc : (ContinuousMap.const I (g 0)) = hp.liftPath (.const I (p (g 0))) (g 0) rfl :=
    (hp.eq_liftPath_iff' _).mpr ⟨rfl,rfl⟩
  rw [← hl,← hc] at eq
  exact eq.symm

omit [T2Space X] in
lemma essentialFromLift (hp : IsCoveringMap p) (g : C(I, E))
    (hne : g 0 ≠ g 1) (he : p (g 0) = p (g 1))
    (hs : ∀ s t : I, s < t → p (g s) = p (g t) → s = 0 ∧ t = 1) :
    SimpleEssential X := by
  let γ : Path (p (g 0)) (p (g 0)) :=
    ⟨⟨p ∘ g,hp.continuous.comp g.continuous⟩,rfl,he.symm⟩
  refine ⟨_,γ,?_,hs⟩
  intro h
  exact hne (closes hp g h)


lemma extract (hp : IsCoveringMap p) (f : C(I, E)) (hf : Injective f)
    (h : p (f 0) = p (f 1)) : SimpleEssential X := by
  have hc : Continuous (fun z : I × I => (z.2 : ℝ) - (z.1 : ℝ)) :=
    (continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst)
  obtain ⟨⟨a,b⟩,⟨hab,he⟩,hm⟩ := (closedPairs hp f hf).isCompact.exists_isMinOn
    ⟨(0,1),zero_lt_one,h⟩ hc.continuousOn
  change a < b at hab
  change p (f a) = p (f b) at he
  let u := Icc.convexComb a b
  have hu : StrictMono u := by
    intro s t hst
    change (u s : ℝ) < (u t : ℝ)
    dsimp [u,Icc.convexComb]
    nlinarith [mul_pos (sub_pos.mpr (show (a : ℝ) < b from hab))
      (sub_pos.mpr (show (s : ℝ) < t from hst))]
  have u0 : u 0 = a := Icc.convexComb_zero a b
  have u1 : u 1 = b := Icc.convexComb_one a b
  refine essentialFromLift hp (f.comp ⟨u,Icc.continuous_convexComb a b⟩) ?_ ?_ ?_
  · exact fun e => (zero_lt_one : (0 : I) < 1).ne (hu.injective (hf e))
  · change p (f (u 0)) = p (f (u 1))
    rwa [u0,u1]
  · intro s t hst eq
    have hmin : (b : ℝ) - a ≤ (u t : ℝ) - u s := hm (show (u s,u t) ∈
      {z : I × I | z.1 < z.2 ∧ p (f z.1) = p (f z.2)} from ⟨hu hst,eq⟩)
    have hs : (a : ℝ) ≤ u s := Icc.le_convexComb hab.le s
    have ht : (u t : ℝ) ≤ b := Icc.convexComb_le hab.le t
    constructor
    · apply hu.injective
      rw [u0]
      exact Subtype.ext (by linarith)
    · apply hu.injective
      rw [u1]
      exact Subtype.ext (by linarith)

end OMA.P_mo_338070

open OMA.P_mo_338070 OMA.S_mo_338070 Function in
theorem OMA.solution : type_of% @OMA.S_mo_338070.main := by
  intro E X _ _ _ p hp
  constructor
  · rintro ⟨f,hf,he⟩
    exact extract hp f hf he
  constructor
  · intro sc g he
    constructor
    · exact closes hp g
    · intro heq
      let q : Path (g 0) (g 0) := ⟨g,rfl,heq.symm⟩
      exact (SimplyConnectedSpace.paths_homotopic q (Path.refl _)).map ⟨p,hp.continuous⟩
  intro sur sc arcs
  have forward : Essential X → ¬ Injective p := by
    rintro ⟨x,γ,h⟩ inj
    let e := (Equiv.ofBijective p ⟨inj,sur⟩).toHomeomorphOfContinuousOpen
      hp.continuous hp.isOpenMap
    have : SimplyConnectedSpace X := e.symm.toHomotopyEquiv.simplyConnectedSpace
    exact h (SimplyConnectedSpace.paths_homotopic _ _)
  have back : ¬ Injective p → SimpleEssential X := by
    intro hn
    by_contra h
    apply hn
    intro a b eq
    by_contra ne
    obtain ⟨f,hf,h0,h1⟩ := arcs a b ne
    exact h (extract hp f hf (by rwa [h0,h1]))
  have forget : SimpleEssential X → Essential X := fun ⟨x,γ,h,_⟩ => ⟨x,γ,h⟩
  exact ⟨⟨forward,forget ∘ back⟩,⟨back ∘ forward,forget⟩⟩
