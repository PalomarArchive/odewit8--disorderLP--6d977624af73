module

public import KuramotoLean.AppendixE

/-!
# `Ψ' > 0` and the lower Bessel bound `K (1 - r²) > 1/2` (T1-4)

`Ψ'(x)` is the variance of `cos` under the von Mises law, hence positive.
At the fixed point `r = Ψ(2Kr)`: `Ψ'(2Kr) = 1 - 1/(2K) - r²`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral Set

namespace Kuramoto
namespace SpecBessel

lemma jmom_var_pos (x : ℝ) : 0 < Jmom 0 x * Jmom 2 x - Jmom 1 x ^ 2 := by
  set m := Jmom 1 x / Jmom 0 x with hm
  have hJ0 : 0 < Jmom 0 x := by
    have := I0_pos x
    rw [I0_eq] at this
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by simpa using h
  have hc : ∀ n : ℕ, Continuous fun θ : ℝ => cos θ ^ n * exp (x * cos θ) := fun n => by fun_prop
  have hint : ∫ θ in (0 : ℝ)..2 * π, (cos θ - m) ^ 2 * exp (x * cos θ) =
      Jmom 2 x - 2 * m * Jmom 1 x + m ^ 2 * Jmom 0 x := by
    have e : ∀ θ, (cos θ - m) ^ 2 * exp (x * cos θ) =
        cos θ ^ 2 * exp (x * cos θ) - (2 * m) * (cos θ ^ 1 * exp (x * cos θ)) +
          m ^ 2 * (cos θ ^ 0 * exp (x * cos θ)) := fun θ => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add
      (((hc 2).intervalIntegrable _ _).sub (((hc 1).intervalIntegrable _ _).const_mul _))
      (((hc 0).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_sub ((hc 2).intervalIntegrable _ _)
        (((hc 1).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hpos : 0 < ∫ θ in (0 : ℝ)..2 * π, (cos θ - m) ^ 2 * exp (x * cos θ) := by
    have hcont : Continuous fun θ : ℝ => (cos θ - m) ^ 2 * exp (x * cos θ) := by fun_prop
    have hnn : ∀ θ, 0 ≤ (cos θ - m) ^ 2 * exp (x * cos θ) := fun θ => by positivity
    by_cases hm0 : m ≤ 0
    · refine integral_pos_of_nonneg hcont hnn (a := 0) (b := π / 2) le_rfl (by positivity)
        (by linarith [pi_pos]) fun θ hθ => ?_
      have : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
      have : 0 < cos θ - m := by linarith
      positivity
    · push_neg at hm0
      refine integral_pos_of_nonneg hcont hnn (a := π / 2) (b := π) (by positivity)
        (by linarith [pi_pos]) (by linarith [pi_pos]) fun θ hθ => ?_
      have : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, pi_pos])
      have : cos θ - m ≠ 0 := by linarith
      positivity
  rw [hint, hm] at hpos
  have e : Jmom 2 x - 2 * (Jmom 1 x / Jmom 0 x) * Jmom 1 x + (Jmom 1 x / Jmom 0 x) ^ 2 * Jmom 0 x =
      (Jmom 0 x * Jmom 2 x - Jmom 1 x ^ 2) / Jmom 0 x := by
    field_simp; ring
  rw [e] at hpos
  exact (div_pos_iff_of_pos_right hJ0).mp hpos

/-- `Ψ' > 0` everywhere. -/
theorem deriv_Ψ_pos (x : ℝ) : 0 < _root_.deriv Ψ x := by
  have h := (hasDerivAt_I1_mom x).div (hasDerivAt_I0 x) (I0_pos x).ne'
  have hΨ : HasDerivAt Ψ _ x := h
  rw [hΨ.deriv]
  have hv := jmom_var_pos x
  have e1 : I0 x = (2 * π)⁻¹ * Jmom 0 x := I0_eq x
  have e2 : I1 x = (2 * π)⁻¹ * Jmom 1 x := I1_eq x
  have hI := I0_pos x
  rw [div_pos_iff_of_pos_right (by positivity)]
  rw [e1, e2]
  have : (2 * π)⁻¹ * Jmom 2 x * ((2 * π)⁻¹ * Jmom 0 x) - (2 * π)⁻¹ * Jmom 1 x * ((2 * π)⁻¹ * Jmom 1 x) =
      (2 * π)⁻¹ ^ 2 * (Jmom 0 x * Jmom 2 x - Jmom 1 x ^ 2) := by ring
  rw [this]; positivity

/-- At the fixed point, `1/2 < K (1 - r²)` (with the upper bound `K_one_sub_lt`: `< 1`). -/
theorem half_lt_K_one_sub {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hfix : r = Ψ (2 * K * r)) :
    1 / 2 < K * (1 - r ^ 2) := by
  have hx : 2 * K * r ≠ 0 := by positivity
  have h1 := deriv_Ψ_pos (2 * K * r)
  rw [(hasDerivAt_Ψ hx).deriv, ← hfix] at h1
  have e : 1 - r / (2 * K * r) - r ^ 2 = 1 - 1 / (2 * K) - r ^ 2 := by field_simp
  rw [e] at h1
  have : 0 < 2 * K * (1 - 1 / (2 * K) - r ^ 2) := by positivity
  have e2 : 2 * K * (1 - 1 / (2 * K) - r ^ 2) = 2 * K * (1 - r ^ 2) - 1 := by field_simp; ring
  linarith

end SpecBessel
end Kuramoto
