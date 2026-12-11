module

public import KuramotoLean.T1.ClassicalAdjSlice

/-! # T1-6. Point evaluation on the Sobolev scale

Increasing the level allows the evaluation functional itself to be
differentiated in angle. This gives joint smoothness by evaluating a
Sobolev-valued orbit against a smoothly varying functional.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ComplexConjugate

namespace Kuramoto.T1

variable {P : Params}

def classCoord (k : Idx P.d) (n : ℕ) : Hd P →L[ℝ] ℂ :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℂ) 2 n).comp (PiLp.proj 2 (fun _ : Idx P.d => L2) k)

private lemma coord_norm (k : Idx P.d) (n : ℕ) : ‖classCoord k n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  exact (lp.norm_apply_le_norm (by norm_num) (WithLp.ofLp w k) n).trans (PiLp.norm_apply_le w k)

def evalTerm (s : ℝ) (p : ℕ) (k : Idx P.d) (n : ℕ) (θ : ℝ) : Hd P →L[ℝ] ℂ :=
  ((((freq n ^ (-s) : ℝ) : ℂ) * (((n : ℂ) + 1) * Complex.I) ^ p) *
    eN (-((n : ℤ) + 1)) θ) • classCoord k n

private lemma evalTerm_deriv (s : ℝ) (p : ℕ) (k : Idx P.d) (n : ℕ) (θ : ℝ) :
    HasDerivAt (evalTerm s p k n) (evalTerm s (p + 1) k n θ) θ := by
  have H := ((eN_hasDerivAt (-((n : ℤ) + 1)) θ).const_mul
    (((freq n ^ (-s) : ℝ) : ℂ) * (((n : ℂ) + 1) * Complex.I) ^ p)).smul_const (classCoord k n)
  apply H.congr_deriv
  unfold evalTerm
  congr 1
  simp only [Int.cast_neg, neg_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, pow_succ]
  ring

private lemma evalTerm_norm (s : ℝ) (p : ℕ) (k : Idx P.d) (n : ℕ) (θ : ℝ) :
    ‖evalTerm s p k n θ‖ ≤ freq n ^ ((p:ℝ) - s) := by
  have hn : ‖((n : ℂ) + 1)‖ = freq n := by
    change ‖((n : ℝ) : ℂ) + 1‖ = (n:ℝ) + 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  rw [evalTerm, norm_smul, norm_mul, norm_mul, norm_eN, mul_one, norm_pow,
    norm_mul, Complex.norm_I, mul_one, hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (freq_pos n).le _)]
  calc
    _ ≤ freq n ^ (-s) * freq n ^ p * 1 := mul_le_mul_of_nonneg_left (coord_norm k n) (by positivity [freq_pos n])
    _ = _ := by
      rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_add (freq_pos _)]
      congr 1; ring

private lemma eval_summable {s : ℝ} {p : ℕ} (hs : (p : ℝ) + 1 < s) :
    Summable fun n : ℕ => freq n ^ ((p : ℝ) - s) := by
  convert summable_freq_rpow (by linarith : ((p : ℝ) - s)/2 < -1/2) using 1
  ring_nf

/-- The order-p angular Fourier evaluation functional at level s, with the
class weight and the two real Fourier modes accounted for separately. -/
def evalSeries (s : ℝ) (p : ℕ) (k : Idx P.d) (θ : ℝ) : Hd P →L[ℝ] ℂ :=
  ∑' n, evalTerm s p k n θ

private lemma evalSeries_deriv {s : ℝ} (p : ℕ) (hs : (p : ℝ) + 2 < s) (k : Idx P.d) (θ : ℝ) :
    HasDerivAt (evalSeries s p k) (evalSeries s (p+1) k θ) θ := by
  apply hasDerivAt_tsum (g := evalTerm s p k) (g' := evalTerm s (p+1) k) (y₀ := (0 : ℝ))
    (eval_summable (p := p+1) (by push_cast; linarith))
    (evalTerm_deriv s p k) (evalTerm_norm s (p+1) k) _ θ
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => evalTerm_norm s p k n 0)
    (eval_summable (by linarith))

theorem evalSeries_contDiff (k : Idx P.d) (n p : ℕ) (s : ℝ)
    (hs : (p : ℝ) + n + 2 < s) : ContDiff ℝ n (evalSeries s p k) := by
  induction n generalizing p with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun θ =>
      (evalSeries_deriv p (by simpa using hs) k θ).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have hn (θ : ℝ) := evalSeries_deriv p (s:=s) (by linarith) k θ
    refine ⟨fun θ => (hn θ).differentiableAt, by simp, ?_⟩
    rw [show _root_.deriv (evalSeries s p k) = evalSeries s (p+1) k from funext fun θ => (hn θ).deriv]
    apply ih
    push_cast at hs ⊢
    linarith

/-- Evaluation of the zero-mean representative in one class. The factor
`4π` is the measure/function Fourier pairing convention. -/
def evalPoint (s : ℝ) (k : Idx P.d) (θ : ℝ) : Hd P →L[ℝ] ℝ :=
  (4 * π) • Complex.reCLM.comp
    ((((2 * π)⁻¹ * (Real.sqrt (P.lam k))⁻¹ : ℝ) : ℂ) • evalSeries s 0 k θ)

private lemma evalPoint_formula (s : ℝ) (hs : 1 < s) (k : Idx P.d) (θ : ℝ) (w : Hd P) :
    evalPoint s k θ w = 4 * π * (∑' n : ℕ,
      conj (measCoeff (Measure.dirac (θ : Circ)) n) * Hd.coeff P s w k n).re := by
  have H := ((ContinuousLinearMap.apply ℝ ℂ) w).map_tsum
    (f := fun n => evalTerm s 0 k n θ)
    (Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => evalTerm_norm s 0 k n θ) (eval_summable (by simpa using hs))))
  change (evalSeries s 0 k θ) w = ∑' n, evalTerm s 0 k n θ w at H
  change 4 * π * (_ * (evalSeries s 0 k θ) w : ℂ).re = _
  rw [H, ← tsum_mul_left]
  congr 2
  apply tsum_congr
  intro n
  rw [measCoeff, integral_dirac, fourier_coe_eq_eN, map_mul, Complex.conj_ofReal, ← eN_neg]
  change (((2 * π)⁻¹ * (Real.sqrt (P.lam k))⁻¹ : ℝ) : ℂ) *
    ((((freq n ^ (-s) : ℝ) : ℂ) * _ ^ 0 * eN (-((n : ℤ) + 1)) θ) * (WithLp.ofLp w k n)) =
    _ * (Hd.coeff P s w k n)
  rw [Hd.coeff, coeff]
  push_cast
  ring

/-- On embedded smooth data, point evaluation recovers the function with its
class average subtracted. -/
theorem evalPoint_funH {h : Idx P.d → ℝ → ℝ} (hh : SmoothPer P h)
    (s : ℝ) (hs : 1 < s) (k : Idx P.d) (θ : ℝ) :
    evalPoint s k θ (funH P s h hh) = meanZero h k θ := by
  rw [← funH_meanZero hh s, evalPoint_formula s hs]
  simp only [coeff_funH]
  have H := integral_circFun (Measure.dirac (θ : Circ)) (meanZero_smooth hh k) (meanZero_integral hh k)
  simpa only [integral_dirac, circFun_coe] using H.symm

/-- Dependence of point evaluation on its angle at Sobolev level s. -/
theorem evalPoint_contDiff (k : Idx P.d) (n : ℕ) (s : ℝ) (hs : (n : ℝ) + 2 < s) :
    ContDiff ℝ n (evalPoint s k) := by
  have H := evalSeries_contDiff k n 0 s (by simpa using hs)
  unfold evalPoint
  apply ContDiff.const_smul
  apply ContDiff.clm_comp (contDiff_const (c := Complex.reCLM))
  exact H.const_smul _

end Kuramoto.T1
