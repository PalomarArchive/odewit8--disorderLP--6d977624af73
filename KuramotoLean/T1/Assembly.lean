module

public import KuramotoLean.T1.SmallLinearAt
public import KuramotoLean.T1.SpectrumBranch

/-! # T1-7. The linear theory on the synchronized stationary branch -/

@[expose] public section

namespace Kuramoto.T1

/-- All linear inputs for the small-disorder branch at coupling greater than one.
The radius, left modes, and Lipschitz bound come from the same family. -/
noncomputable def linearTheory_stBranch (P : Params) (hK : 1 < P.K) : LinearTheory P hK :=
  Classical.choice <| by
    obtain ⟨η, hη, hbranch, C, hC, A, hA⟩ := exists_linearAt_stBranch P hK
    exact ⟨{
      δ₁ := η
      δ₁_pos := hη
      δ₁_le := hbranch
      lin := A
      Cv := C
      Cv_nonneg := hC.le
      v0_lip := hA
      ker0 := ker0_stBranch P hK }⟩

end Kuramoto.T1
