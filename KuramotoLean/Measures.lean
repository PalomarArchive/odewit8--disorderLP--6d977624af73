module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import KuramotoLean.Spaces

/-!
# Probability measures as elements of negative Sobolev spaces (block A3)

A probability measure `μ` on `𝕋 = AddCircle (2π)` has Fourier coefficients
`μ̂_m = (2π)⁻¹ ∫ e^{-imθ} μ(dθ)` with `|μ̂_m| ≤ (2π)⁻¹`. Against zero-mean test functions the mode
`m = 0` is invisible, so `μ` defines an element of `H^s` for every `s < -1/2`. The norm bound is
uniform over probability measures [LP, (2.4)].
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace Kuramoto

/-- The circle `𝕋 = ℝ/2πℤ`. -/
abbrev Circ := AddCircle (2 * π)

instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- `μ̂_{n+1} = (2π)⁻¹ ∫ e^{-i(n+1)θ} μ(dθ)`. -/
def measCoeff (μ : Measure Circ) (n : ℕ) : ℂ :=
  (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ x, fourier (-((n : ℤ) + 1)) x ∂μ

lemma norm_measCoeff_le (μ : Measure Circ) [IsProbabilityMeasure μ] (n : ℕ) :
    ‖measCoeff μ n‖ ≤ (2 * π)⁻¹ := by
  have h1 : ‖∫ x, fourier (-((n : ℤ) + 1)) x ∂μ‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
      (f := fun x => fourier (-((n : ℤ) + 1)) x) (Filter.Eventually.of_forall fun x =>
        (ContinuousMap.norm_coe_le_norm _ x).trans (fourier_norm _).le)
    simpa using this
  rw [measCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * ‖∫ x, fourier (-((n : ℤ) + 1)) x ∂μ‖ ≤ (2 * π)⁻¹ * 1 := by gcongr
    _ = (2 * π)⁻¹ := mul_one _

/-- `n ↦ (n+1)^{2s}` is summable for `s < -1/2`. -/
lemma summable_freq_rpow {s : ℝ} (hs : s < -1 / 2) :
    Summable fun n : ℕ => freq n ^ (2 * s) := by
  have h : Summable fun n : ℕ => (n : ℝ) ^ (2 * s) := Real.summable_nat_rpow.mpr (by linarith)
  have h' := (summable_nat_add_iff 1).mpr h
  refine h'.congr fun n => ?_
  simp [freq]

lemma memℓp_ofMeasure {s : ℝ} (hs : s < -1 / 2) (μ : Measure Circ) [IsProbabilityMeasure μ] :
    Memℓp (fun n => ((freq n ^ s : ℝ) : ℂ) * measCoeff μ n) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_freq_rpow hs).mul_left ((2 * π)⁻¹ ^ 2))
  have hf := freq_pos n
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast (freq n ^ s), ← Real.rpow_mul hf.le, mul_comm]
  push_cast
  rw [mul_comm s 2]
  gcongr
  exact norm_measCoeff_le μ n

/-- The probability measure `μ` as an element of level `s < -1/2`. -/
def ofMeasure {s : ℝ} (hs : s < -1 / 2) (μ : Measure Circ) [IsProbabilityMeasure μ] : L2 :=
  ofMem _ (memℓp_ofMeasure hs μ)

/-- `ofMeasure` has the Fourier coefficients of `μ`. -/
lemma coeff_ofMeasure {s : ℝ} (hs : s < -1 / 2) (μ : Measure Circ) [IsProbabilityMeasure μ]
    (n : ℕ) : coeff s (ofMeasure hs μ) n = measCoeff μ n := by
  have hf := freq_pos n
  simp only [coeff, ofMeasure, ofMem_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add hf, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Uniform bound [LP, (2.4)]: probability measures form a bounded set at every level
`s < -1/2`. -/
lemma exists_norm_ofMeasure_le {s : ℝ} (hs : s < -1 / 2) :
    ∃ C, ∀ (μ : Measure Circ) [IsProbabilityMeasure μ], ‖ofMeasure hs μ‖ ≤ C := by
  refine ⟨Real.sqrt ((2 * π)⁻¹ ^ 2 * ∑' n, freq n ^ (2 * s)), fun μ _ => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq_eq_tsum, ← tsum_mul_left]
  refine (summable_norm_sq _).tsum_le_tsum (fun n => ?_)
    ((summable_freq_rpow hs).mul_left _)
  have hf := freq_pos n
  change ‖((freq n ^ s : ℝ) : ℂ) * measCoeff μ n‖ ^ 2 ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast (freq n ^ s), ← Real.rpow_mul hf.le, mul_comm]
  push_cast
  rw [mul_comm s 2]
  gcongr
  exact norm_measCoeff_le μ n

/-! ## Vectors of probability measures -/

variable (P : Params)

/-- A vector `(μᵏ)ₖ` of probability measures, one per frequency class. -/
structure ProbVec where
  /-- The measure of class `k`. -/
  μ : Idx P.d → Measure Circ
  isProb : ∀ k, IsProbabilityMeasure (μ k)

attribute [instance] ProbVec.isProb

/-- A vector of probability measures as an element of `H^s_d`, `s < -1/2`. -/
def ProbVec.toHd {s : ℝ} (hs : s < -1 / 2) (p : ProbVec P) : Hd P :=
  WithLp.toLp 2 fun k => ((Real.sqrt (P.lam k) : ℝ) : ℂ) • ofMeasure hs (p.μ k)

/-- `toHd` has the Fourier coefficients of the measures. -/
lemma ProbVec.coeff_toHd {s : ℝ} (hs : s < -1 / 2) (p : ProbVec P) (k : Idx P.d) (n : ℕ) :
    Hd.coeff P s (p.toHd P hs) k n = measCoeff (p.μ k) n := by
  have hl : Real.sqrt (P.lam k) ≠ 0 := (Real.sqrt_pos.mpr (P.lam_pos k)).ne'
  have h := coeff_ofMeasure hs (p.μ k) n
  simp only [coeff, ofMeasure, ofMem_apply] at h
  simp only [Hd.coeff, coeff, ProbVec.toHd, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hc : (((Real.sqrt (P.lam k))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (P.lam k) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hl, Complex.ofReal_one]
  rw [← h]
  change _ * (_ * (_ * (((freq n ^ s : ℝ) : ℂ) * measCoeff (p.μ k) n))) = _
  linear_combination
    (((freq n ^ (-s) : ℝ) : ℂ) * (((freq n ^ s : ℝ) : ℂ) * measCoeff (p.μ k) n)) * hc

/-- Uniform bound [LP, (2.4)] for vectors of probability measures. -/
lemma exists_norm_toHd_le {s : ℝ} (hs : s < -1 / 2) :
    ∃ C, ∀ p : ProbVec P, ‖p.toHd P hs‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_ofMeasure_le hs
  refine ⟨Real.sqrt (∑ k, P.lam k * C ^ 2), fun p => Real.le_sqrt_of_sq_le ?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun k _ => ?_
  have hl := P.lam_pos k
  simp only [ProbVec.toHd, PiLp.toLp_apply]
  rw [lp.norm_const_smul (p := 2) (by norm_num), mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hl.le]
  gcongr
  exact hC (p.μ k)

end Kuramoto
