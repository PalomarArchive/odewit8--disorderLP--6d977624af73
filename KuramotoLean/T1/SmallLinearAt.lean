module

public import KuramotoLean.T1.ClassicalAdjoint
public import KuramotoLean.T1.SmallDisorder

/-! # T1-6: the classical linear dynamics on the small-disorder branch -/

@[expose] public section
noncomputable section

namespace Kuramoto.T1

/-- For a normalized left mode and a transverse decay estimate, the concrete
semigroup has every field of `LinearAt`, including the classical adjoint. -/
def linearAt_of_decay {P : Params} {δ r g C : ℝ} (hr : SelfCons P δ r)
    (V : V0Data P δ r) (hg : 0 < g) (hC : 0 < C) (hd : StableDecay V g C) :
    LinearAt P δ r hr where
  V := V
  I := linearInputsFor_of_decay hr V hg hC hd
  adj := ⟨adjSmooth_of_Taq _ (fun _ _ => rfl)⟩
  Tcont := Tq_cont δ r 0 (-1)

/-- The normalized `LinearAt` family on the actual stationary branch and its
base-relative H¹ estimate. The two inputs are the model parameters and `K > 1`. -/
theorem exists_linearAt_stBranch (P : Params) (hK : 1 < P.K) :
    let B := stBranch P hK
    ∃ (η : ℝ) (hη : 0 < η) (hb : η ≤ B.δ₀), ∃ L > (0:ℝ),
    ∃ A : ∀ (δ : ℝ) (h : |δ| < η), LinearAt P δ (B.rδ δ)
        (stBranch_selfCons P hK δ (abs_lt.mp (h.trans_le hb)).1 (abs_lt.mp (h.trans_le hb)).2),
      ∀ δ h, ‖(A δ h).I.prof.v0 1 - (A 0 (by simpa using hη)).I.prof.v0 1‖ ≤ L*|δ| := by
  obtain ⟨η,hη,hb,L,hL,g,hg,C,hC,V,H⟩ := exists_decay_family P hK
  refine ⟨η,hη,hb,L,hL, fun δ h => linearAt_of_decay _ (V δ h) hg hC (H δ h).1, ?_⟩
  exact fun δ h => (H δ h).2

end Kuramoto.T1
