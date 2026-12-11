module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The singular kernel integral for the Dyson-Duhamel series (T1-3)

`∫_0^t (t-r)^{-1/2} e^{λ r} dr ≤ 2 λ^{-1/2} e^{λ t}` (Engel-Nagel III.3 / Henry 1.2: the
Miyadera-Voigt condition for the kernel `s^{-1/2}`).
-/

@[expose] public section

noncomputable section

namespace Kuramoto
namespace Volt

open MeasureTheory intervalIntegral Set Real

/-- `∫_0^t u^{-1/2} e^{-λu} du ≤ 2 λ^{-1/2}`. -/
lemma integral_rpow_exp_le (lam t : ℝ) (hl : 0 < lam) (ht : 0 ≤ t) :
    ∫ u in (0:ℝ)..t, u ^ (-(1/2:ℝ)) * exp (-(lam * u)) ≤ 2 * lam ^ (-(1/2:ℝ)) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (-(1/2:ℝ)) * exp (-(lam * u))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1/2:ℝ)) (b := lam)
      (by norm_num) one_pos hl
    simpa [Real.rpow_one] using this
  have h1 : ∫ u in (0:ℝ)..t, u ^ (-(1/2:ℝ)) * exp (-(lam * u)) =
      ∫ u in Ioc 0 t, u ^ (-(1/2:ℝ)) * exp (-(lam * u)) := intervalIntegral.integral_of_le ht
  rw [h1]
  have h2 : ∫ u in Ioc 0 t, u ^ (-(1/2:ℝ)) * exp (-(lam * u)) ≤
      ∫ u in Ioi 0, u ^ (-(1/2:ℝ)) * exp (-(lam * u)) :=
    setIntegral_mono_set hint (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
      fun u hu => (mul_pos (rpow_pos_of_pos hu _) (exp_pos _)).le) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  refine h2.trans ?_
  have h3 := integral_rpow_mul_exp_neg_mul_Ioi (a := 1/2) (r := lam) (by norm_num) hl
  have e : (-(1/2:ℝ)) = 1/2 - 1 := by norm_num
  rw [e, h3, Real.Gamma_one_half_eq]
  have hpi : Real.sqrt π ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
  have : (1 / lam) ^ (1/2:ℝ) = lam ^ (-(1/2:ℝ)) := by
    rw [one_div, Real.inv_rpow hl.le, Real.rpow_neg hl.le]
  rw [this]
  exact mul_le_mul_of_nonneg_left hpi (Real.rpow_nonneg hl.le _) |>.trans_eq (by ring_nf)

/-- `∫_0^t (t-r)^{-1/2} e^{λ r} dr ≤ 2 λ^{-1/2} e^{λ t}`. -/
lemma integral_kernel_le (lam t : ℝ) (hl : 0 < lam) (ht : 0 ≤ t) :
    ∫ r in (0:ℝ)..t, (t - r) ^ (-(1/2:ℝ)) * exp (lam * r) ≤ 2 * lam ^ (-(1/2:ℝ)) * exp (lam * t) := by
  have h := integral_rpow_exp_le lam t hl ht
  have e : ∫ r in (0:ℝ)..t, (t - r) ^ (-(1/2:ℝ)) * exp (lam * r) =
      exp (lam * t) * ∫ u in (0:ℝ)..t, u ^ (-(1/2:ℝ)) * exp (-(lam * u)) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => u ^ (-(1/2:ℝ)) * exp (-(lam * u))) (a := 0) (b := t) t
    rw [sub_zero, sub_self] at h1
    have h2 : ∫ r in (0:ℝ)..t, (t - r) ^ (-(1/2:ℝ)) * exp (lam * r) =
        ∫ r in (0:ℝ)..t, exp (lam * t) * ((t - r) ^ (-(1/2:ℝ)) * exp (-(lam * (t - r)))) := by
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [← mul_assoc, mul_comm (exp (lam * t)), mul_assoc, ← Real.exp_add]
      congr 2; ring_nf
    rw [h2, intervalIntegral.integral_const_mul]
    congr 1
  rw [e]
  nlinarith [exp_pos (lam * t)]

end Volt
end Kuramoto
