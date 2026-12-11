module

public import KuramotoLean.MildEquation

/-! # T1-6: the invisible Fourier mode of a smooth profile -/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace Kuramoto.T1

/-- Only classwise constants vanish under the Sobolev Fourier embedding. -/
theorem funH_zero_constant (P : Params) (s : ℝ) {v : Idx P.d → ℝ → ℝ}
    (hv : SmoothPer P v) (hz : funH P s v hv = 0) :
    ∃ c : Idx P.d → ℝ, ∀ k θ, v k θ = c k := by
  let g := meanZero (P := P) v
  have hg := meanZero_smooth hv
  have hzero : funH P s g hg = 0 := (funH_meanZero hv s).trans hz
  have hf (k : Idx P.d) (n : ℕ) : fc (g k) ((n : ℤ) + 1) = 0 := by
    rw [← coeff_funH hg s k n, hzero]
    simp [Hd.coeff, coeff]
  refine ⟨fun k => (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), v k t, fun k θ => ?_⟩
  have h := integral_circFun (Measure.dirac (θ : Circ)) (hg k) (meanZero_integral hv k)
  change ∫ x, circFun (hg k) x ∂Measure.dirac (θ : Circ) =
    4 * π * (∑' n : ℕ, (starRingEnd ℂ) (measCoeff (Measure.dirac (θ : Circ)) n) *
        fc (g k) ((n : ℤ) + 1)).re at h
  simp only [hf, mul_zero, tsum_zero, Complex.zero_re, integral_dirac, circFun_coe] at h
  exact sub_eq_zero.mp h

end Kuramoto.T1
