import Mathlib

/-!
# A uniform extension proof for arbitrary real-valued absolute values
Source: Thomas Browning, https://mathoverflow.net/questions/514319

The question asks for a proof without splitting into archimedean and
nonarchimedean cases. We prove the extension assertion directly. Neither
completeness nor a formula for the unique extension over a complete base
is needed. The normalized determinant formula is suggested in the post
as a possible sufficient route, not required for the extension problem.
-/

namespace OMA.S_mo_514319

theorem main : ∀ (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (v : AbsoluteValue K ℝ),
    ∃ w : AbsoluteValue L ℝ, ∀ a : K, w (algebraMap K L a) = v a := by
  sorry

end OMA.S_mo_514319
