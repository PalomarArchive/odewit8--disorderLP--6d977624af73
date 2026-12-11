module

public import KuramotoLean.T1.Operators

/-!
# T1-1, part C: Fourier coefficients of products with `cos`, `sin`, `J∗`

`fc (f cos) m = (f̂_{m-1} + f̂_{m+1})/2`, `fc (f sin) m = (f̂_{m-1} - f̂_{m+1})/(2i)`, and the
action of `J∗v` (a combination of the modes `±1`) on Fourier coefficients.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral
open scoped ComplexConjugate

namespace Kuramoto
namespace T1

lemma eN_cos (m : ℤ) (θ : ℝ) :
    (Real.cos θ : ℂ) * eN m θ = (eN (m - 1) θ + eN (m + 1) θ) / 2 := by
  have h1 : eN (m - 1) θ = eN m θ * Complex.exp (Complex.I * θ) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : eN (m + 1) θ = eN m θ * Complex.exp (-(Complex.I * θ)) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2, Complex.ofReal_cos, Complex.cos]
  ring_nf

lemma eN_sin (m : ℤ) (θ : ℝ) :
    (Real.sin θ : ℂ) * eN m θ * (2 * Complex.I) = eN (m - 1) θ - eN (m + 1) θ := by
  have h1 : eN (m - 1) θ = eN m θ * Complex.exp (Complex.I * θ) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : eN (m + 1) θ = eN m θ * Complex.exp (-(Complex.I * θ)) := by
    unfold eN; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1, h2, Complex.ofReal_sin, Complex.sin]
  have : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma fc_mul_cos {f : ℝ → ℝ} (hf : Continuous f) (m : ℤ) :
    fc (fun θ => f θ * Real.cos θ) m = (fc f (m - 1) + fc f (m + 1)) / 2 := by
  unfold fc
  have hc : ∀ j : ℤ, IntervalIntegrable (fun θ => (f θ : ℂ) * eN j θ) volume 0 (2 * π) :=
    fun j => (continuous_ofReal_mul_eN hf j).intervalIntegrable _ _
  have e : ∫ θ in (0 : ℝ)..(2 * π), ((f θ * Real.cos θ : ℝ) : ℂ) * eN m θ =
      ((∫ θ in (0 : ℝ)..(2 * π), (f θ : ℂ) * eN (m - 1) θ) +
        ∫ θ in (0 : ℝ)..(2 * π), (f θ : ℂ) * eN (m + 1) θ) / 2 := by
    rw [← intervalIntegral.integral_add (hc _) (hc _), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have := eN_cos m θ
    rw [Complex.ofReal_mul]
    linear_combination (f θ : ℂ) * this
  rw [e]; ring

lemma fc_mul_sin {f : ℝ → ℝ} (hf : Continuous f) (m : ℤ) :
    fc (fun θ => f θ * Real.sin θ) m * (2 * Complex.I) = fc f (m - 1) - fc f (m + 1) := by
  unfold fc
  have hc : ∀ j : ℤ, IntervalIntegrable (fun θ => (f θ : ℂ) * eN j θ) volume 0 (2 * π) :=
    fun j => (continuous_ofReal_mul_eN hf j).intervalIntegrable _ _
  have e : (∫ θ in (0 : ℝ)..(2 * π), ((f θ * Real.sin θ : ℝ) : ℂ) * eN m θ) * (2 * Complex.I) =
      (∫ θ in (0 : ℝ)..(2 * π), (f θ : ℂ) * eN (m - 1) θ) -
        ∫ θ in (0 : ℝ)..(2 * π), (f θ : ℂ) * eN (m + 1) θ := by
    rw [← intervalIntegral.integral_sub (hc _) (hc _), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have := eN_sin m θ
    rw [Complex.ofReal_mul]
    linear_combination (f θ : ℂ) * this
  linear_combination (((2 * π)⁻¹ : ℝ) : ℂ) * e

/-- `fc` of a constant. -/
lemma fc_const (c : ℝ) (j : ℤ) : fc (fun _ => c) j = if j = 0 then (c : ℂ) else 0 := by
  by_cases hj : j = 0
  · subst hj
    have : fc (fun _ => c) 0 = (((2 * π)⁻¹ : ℝ) : ℂ) * ((2 * π * c : ℝ) : ℂ) := by
      unfold fc
      have e : (fun θ : ℝ => ((c : ℝ) : ℂ) * eN 0 θ) = fun _ => (c : ℂ) := by
        funext θ; simp [eN]
      simp only [e, intervalIntegral.integral_const]
      simp
    rw [this]; simp; field_simp
  · rw [if_neg hj]
    have h := fc_deriv (f := fun _ : ℝ => c) (SPer.const c) j
    have e : _root_.deriv (fun _ : ℝ => c) = fun _ => 0 := funext fun x => deriv_const x c
    rw [e, fc_zero] at h
    have hI : Complex.I * (j : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hj)
    exact (mul_eq_zero.mp h.symm).resolve_left hI

/-- The two moments of `v` through its mode `1`. -/
lemma integral_cos_eq {v : ℝ → ℝ} (hv : Continuous v) :
    ∫ t in (0 : ℝ)..(2 * π), Real.cos t * v t = 2 * π * (fc v 1).re := by
  have h := fc_mul_cos hv 0
  have e : fc (fun θ => v θ * Real.cos θ) 0 = (((2 * π)⁻¹ : ℝ) : ℂ) *
      ((∫ θ in (0 : ℝ)..(2 * π), v θ * Real.cos θ : ℝ) : ℂ) := by
    unfold fc
    rw [← intervalIntegral.integral_ofReal]
    simp [eN]
  have hneg : fc v (0 - 1) = conj (fc v 1) := by
    rw [show (0 : ℤ) - 1 = -1 by norm_num, fc_neg]
  rw [e, hneg, show (0 : ℤ) + 1 = 1 by norm_num] at h
  have h2 := congrArg Complex.re h
  rw [Complex.re_ofReal_mul, Complex.ofReal_re] at h2
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.conj_re] at h2
  have e2 : ∫ t in (0 : ℝ)..(2 * π), Real.cos t * v t =
      ∫ θ in (0 : ℝ)..(2 * π), v θ * Real.cos θ := by
    congr 1; funext θ; ring
  rw [e2]
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp at h2 ⊢
  linarith

lemma integral_sin_eq {v : ℝ → ℝ} (hv : Continuous v) :
    ∫ t in (0 : ℝ)..(2 * π), Real.sin t * v t = -(2 * π * (fc v 1).im) := by
  have h := fc_mul_sin hv 0
  have e : fc (fun θ => v θ * Real.sin θ) 0 = (((2 * π)⁻¹ : ℝ) : ℂ) *
      ((∫ θ in (0 : ℝ)..(2 * π), v θ * Real.sin θ : ℝ) : ℂ) := by
    unfold fc
    rw [← intervalIntegral.integral_ofReal]
    simp [eN]
  have hneg : fc v (0 - 1) = conj (fc v 1) := by
    rw [show (0 : ℤ) - 1 = -1 by norm_num, fc_neg]
  rw [e, hneg, show (0 : ℤ) + 1 = 1 by norm_num] at h
  have h2 := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.sub_im, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im] at h2
  have e2 : ∫ t in (0 : ℝ)..(2 * π), Real.sin t * v t =
      ∫ θ in (0 : ℝ)..(2 * π), v θ * Real.sin θ := by
    congr 1; funext θ; ring
  rw [e2]
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp at h2 ⊢
  nlinarith

end T1
end Kuramoto
