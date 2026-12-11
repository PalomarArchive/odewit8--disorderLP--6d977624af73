module

public import KuramotoLean.MainTheorem
public import KuramotoLean.T1.SpectrumKer

@[expose] public section

namespace Kuramoto

/-- `Ladj0Ker1` for the chosen branch value `r₀`: discharges `LinearTheory.ker0`. -/
theorem ker0_stBranch (P : Params) (hK : 1 < P.K) : Ladj0Ker1 P (stBranch P hK).r₀ := by
  obtain ⟨-, hr₀, hfix, -, -, -⟩ := stBranch_spec P hK
  exact ladj0Ker1 P (by linarith) hr₀ hfix

end Kuramoto
