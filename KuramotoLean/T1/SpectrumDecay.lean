module

public import KuramotoLean.T1.SpectrumGapFlow
public import KuramotoLean.T1.SpectrumProjection
public import KuramotoLean.T1.SpectrumLeftMode
public import KuramotoLean.T1.SemigroupRot

/-! # T1-4: zero-disorder decay on the stable projection at every phase -/

@[expose] public section

noncomputable section

open Real

namespace Kuramoto.SpecEnergy

/-- At zero disorder there is one pair of positive decay constants for all phases
and every admissible normalization of the left eigenvector. -/
theorem exists_Tq_Ps_decay_zero (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (V : V0Data P 0 r) (ψ τ : ℝ) (u : Hd P), 0 ≤ τ →
      ‖T1.Tq 0 r ψ (-1) τ (V.prof.Ps (-1) ψ u)‖ ≤
        C * exp (-γ * τ) * ‖V.prof.Ps (-1) ψ u‖ := by
  let r := (stBranch P hK).r₀
  obtain ⟨γ, hγ, C, hC, hdec⟩ := exists_Tq_transverse_decay_stBranch P hK
  refine ⟨γ, hγ, C, hC, fun V ψ τ u hτ => ?_⟩
  let x := rotH P (-ψ) u
  have hx : rotH P ψ x = u := by
    have h := rotH_add P ψ (-ψ)
    rw [add_neg_cancel, rotH_zero] at h
    exact (DFunLike.congr_fun h u).symm
  let y := V.prof.Ps (-1) 0 x
  have hp : rotH P ψ y = V.prof.Ps (-1) ψ u := by
    have h := DFunLike.congr_fun (V.prof.rotH_comp_Ps (-1) ψ) x
    change rotH P ψ y = V.prof.Ps (-1) ψ (rotH P ψ x) at h
    rwa [hx] at h
  have ht : T1.Tq 0 r ψ (-1) τ (rotH P ψ y) = rotH P ψ (T1.Tq 0 r 0 (-1) τ y) :=
    DFunLike.congr_fun (T1.Tq_rot (P := P) 0 r ψ (-1) τ) y
  change ‖T1.Tq 0 r ψ (-1) τ (V.prof.Ps (-1) ψ u)‖ ≤ _
  rw [← hp, ht, norm_rotH, norm_rotH]
  dsimp only [y]
  rw [Ps_zero_eq_transverse P hK V x]
  exact hdec τ hτ x

/-- The `LinearInputs.decay` estimate for the explicit zero-disorder profile. -/
theorem Tq_decay_zero_field (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    let V := v0Data_zero P hK
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ψ τ (u : Hd P), 0 < τ →
      ‖T1.Tq 0 r ψ (-1) τ (V.prof.Ps (-1) ψ u)‖ ≤
        C * exp (-γ * τ) * ‖V.prof.Ps (-1) ψ u‖ := by
  obtain ⟨γ, hγ, C, hC, hdec⟩ := exists_Tq_Ps_decay_zero P hK
  exact ⟨γ, hγ, C, hC, fun ψ τ u hτ => hdec (v0Data_zero P hK) ψ τ u hτ.le⟩

end Kuramoto.SpecEnergy
