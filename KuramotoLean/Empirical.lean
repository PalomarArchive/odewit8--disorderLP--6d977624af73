module

public import KuramotoLean.Particles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Empirical measures as a process in `H^{-1}_d`

Luçon–Poquet, arXiv:1505.00497, (1.4) and (2.4). For a configuration `x` of lifted angles, the
vector of empirical measures `(μ_Nᵏ)ₖ` is an element of `H^{-1}_d` as soon as every class is
nonempty, which holds for large `N` under admissibility. The map `x ↦ μ_N(x)` is Hölder-`1/2`
for the sup norm on `x` (the Dirac masses at `x` and `y` are `√|x - y|`-close in `H^{-1}`), so
`t ↦ μ_{N,t}` is continuous whenever the lifted angles are.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped ENNReal NNReal

namespace Kuramoto

variable (P : Params) (w : ℕ → Idx P.d) (N : ℕ)

/-- Under admissibility every class count is eventually positive, since `Nᵏ / N → λᵏ > 0`. -/
theorem eventually_classCount_pos (hw : Admissible P w) :
    ∀ᶠ N : ℕ in atTop, ∀ k, 0 < classCount P w N k := by
  rw [Filter.eventually_all]
  intro k
  have h := (hw.1 k).eventually (lt_mem_nhds (P.lam_pos k))
  filter_upwards [h] with N hN
  by_contra hc
  have h0 : classCount P w N k = 0 := Nat.eq_zero_of_not_pos hc
  simp [propN, h0] at hN

variable {P w N}

/-- The vector of empirical measures of the configuration `x`, when all classes are nonempty. -/
def empiricalVec (x : Fin N → ℝ) (h : ∀ k, 0 < classCount P w N k) : ProbVec P where
  μ k := empirical P w N x k
  isProb k := isProbabilityMeasure_empirical P w N x k (h k)

/-- The level `-1` is below the threshold `-1/2`. -/
lemma neg_one_lt : (-1 : ℝ) < -1 / 2 := by norm_num

/-! ## Fourier coefficients of Dirac masses and empirical measures -/

/-- The Fourier mode `e^{-i m x}` of a point of the circle. -/
lemma fourier_neg_coe (n : ℕ) (x : ℝ) :
    fourier (-((n : ℤ) + 1)) (x : Circ) = Complex.exp (((-(freq n * x) : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have : (2 * π : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast this
  simp only [freq]
  push_cast
  field_simp

/-- Fourier coefficients of a Dirac mass: `δ̂_x(m) = (2π)⁻¹ e^{-imx}`. -/
lemma measCoeff_dirac (x : ℝ) (n : ℕ) :
    measCoeff (Measure.dirac (x : Circ)) n =
      (((2 * π)⁻¹ : ℝ) : ℂ) * Complex.exp (((-(freq n * x) : ℝ) : ℂ) * Complex.I) := by
  rw [measCoeff, integral_dirac, fourier_neg_coe]

/-- `|e^{-imx} - e^{-imy}| ≤ min(2, m |x - y|)`. -/
lemma norm_exp_sub_le (n : ℕ) (x y : ℝ) :
    ‖Complex.exp (((-(freq n * x) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(freq n * y) : ℝ) : ℂ) * Complex.I)‖ ≤ min 2 (freq n * |x - y|) := by
  have e : Complex.exp (((-(freq n * x) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(freq n * y) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(freq n * y) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((freq n * (y - x) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine le_min ?_ ?_
  · calc _ ≤ ‖Complex.exp (Complex.I * ((freq n * (y - x) : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
  · refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (freq_pos n), abs_sub_comm]

/-- Coefficients of the empirical measure of a nonempty class. -/
lemma measCoeff_empirical (x : Fin N → ℝ) (k : Idx P.d) (n : ℕ) :
    measCoeff (empirical P w N x k) n =
      (((2 * π)⁻¹ : ℝ) : ℂ) * (((classCount P w N k : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
          Complex.exp (((-(freq n * x j) : ℝ) : ℂ) * Complex.I) := by
  rw [measCoeff, empirical, integral_smul_measure,
    integral_finsetSum_measure (fun j _ => by
      exact (integrable_dirac' (f := fun z : Circ => fourier (-((n : ℤ) + 1)) z) (a := (x j : Circ))
        (by exact (fourier _).continuous.measurable.stronglyMeasurable) eNorm_lt_top))]
  simp_rw [integral_dirac, fourier_neg_coe]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  ring

/-! ## A Hölder-`1/2` estimate at level `-1` -/

/-- The profile `min(4/m², h²)` of the squared coefficient difference at level `-1`. -/
def prof (h : ℝ) (n : ℕ) : ℝ := min (4 / freq n ^ 2) (h ^ 2)

lemma prof_nonneg (h : ℝ) (n : ℕ) : 0 ≤ prof h n :=
  le_min (by have := freq_pos n; positivity) (sq_nonneg _)

/-- Partial sums of the profile: `∑_{n<L} min(4/m², h²) ≤ M h² + 4/M` for every `M ≥ 1`. -/
lemma sum_prof_le (h : ℝ) (M : ℕ) (hM : 1 ≤ M) (L : ℕ) :
    ∑ n ∈ Finset.range L, prof h n ≤ M * h ^ 2 + 4 / M := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h4 : (0 : ℝ) ≤ 4 / M := by positivity
  have key : ∀ L, M ≤ L → ∑ n ∈ Finset.range L, prof h n ≤ M * h ^ 2 + 4 / M - 4 / L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base =>
      have : ∑ n ∈ Finset.range M, prof h n ≤ ∑ n ∈ Finset.range M, h ^ 2 :=
        Finset.sum_le_sum fun n _ => min_le_right _ _
      simpa using this
    | succ L hL ih =>
      rw [Finset.sum_range_succ]
      have hL' : (1 : ℝ) ≤ L := le_trans hM' (by exact_mod_cast hL)
      have hp : prof h L ≤ 4 / (L : ℝ) - 4 / ((L + 1 : ℕ) : ℝ) := by
        refine (min_le_left _ _).trans ?_
        simp only [freq]
        push_cast
        have hL0 : (0 : ℝ) < L := by linarith
        rw [div_sub_div _ _ hL0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  by_cases hL : M ≤ L
  · have := key L hL
    have : (0 : ℝ) ≤ 4 / L := by positivity
    linarith
  · have h1 : ∑ n ∈ Finset.range L, prof h n ≤ ∑ n ∈ Finset.range L, h ^ 2 :=
      Finset.sum_le_sum fun n _ => min_le_right _ _
    have h2 : (L : ℝ) ≤ M := by exact_mod_cast (not_le.mp hL).le
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    nlinarith [sq_nonneg h]

/-- Partial sums of the profile are `≤ 6h` for `0 ≤ h ≤ 1`. -/
lemma sum_prof_le_six (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (L : ℕ) :
    ∑ n ∈ Finset.range L, prof h n ≤ 6 * h := by
  rcases h0.eq_or_lt with rfl | hp
  · have : ∀ n, prof 0 n = 0 := fun n =>
      le_antisymm ((min_le_right _ _).trans (by simp)) (prof_nonneg _ _)
    simp [this]
  · set M := ⌈1 / h⌉₊ with hMdef
    have hM1 : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
    have hM2 : 1 / h ≤ M := Nat.le_ceil _
    have hM3 : (M : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1h : 1 ≤ 1 / h := by rw [le_div_iff₀ hp]; linarith
    have hMle : (M : ℝ) * h ≤ 2 := by
      have : (M : ℝ) * h < (1 / h + 1) * h := by gcongr
      have e : (1 / h + 1) * h = 1 + h := by field_simp
      linarith
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    have e1 : (M : ℝ) * h ^ 2 ≤ 2 * h := by nlinarith
    have e2 : 4 / (M : ℝ) ≤ 4 * h := by
      rw [div_le_iff₀ hMpos]
      have : 1 ≤ (M : ℝ) * h := by
        have := mul_le_mul_of_nonneg_right hM2 hp.le
        rwa [one_div, inv_mul_cancel₀ hp.ne'] at this
      linarith
    linarith [sum_prof_le h M hM1 L]

/-- If two probability measures have Fourier coefficients `h`-close in the sense
`|μ̂_m - ν̂_m| ≤ (2π)⁻¹ min(2, m h)`, they are `√h`-close in `H^{-1}` (`0 ≤ h ≤ 1`). -/
lemma norm_ofMeasure_sub_le_of_coeff (μ ν : Measure Circ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hΔ : ∀ n, ‖measCoeff μ n - measCoeff ν n‖ ≤ (2 * π)⁻¹ * min 2 (freq n * h)) :
    ‖ofMeasure neg_one_lt μ - ofMeasure neg_one_lt ν‖ ≤ (2 * π)⁻¹ * Real.sqrt 6 * Real.sqrt h := by
  have hpi : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  have hterm : ∀ n, ‖(ofMeasure neg_one_lt μ - ofMeasure neg_one_lt ν) n‖ ^ 2 ≤
      (2 * π)⁻¹ ^ 2 * prof h n := by
    intro n
    have hf := freq_pos n
    have hco : (ofMeasure neg_one_lt μ - ofMeasure neg_one_lt ν) n =
        ((freq n ^ (-1 : ℝ) : ℝ) : ℂ) * (measCoeff μ n - measCoeff ν n) := by
      change ((freq n ^ (-1 : ℝ) : ℝ) : ℂ) * measCoeff μ n -
        ((freq n ^ (-1 : ℝ) : ℝ) : ℂ) * measCoeff ν n = _
      ring
    rw [hco, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.rpow_neg_one, mul_pow]
    have hm0 : 0 ≤ min 2 (freq n * h) := le_min (by norm_num) (by positivity)
    have hd : ‖measCoeff μ n - measCoeff ν n‖ ^ 2 ≤ ((2 * π)⁻¹ * min 2 (freq n * h)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hΔ n) 2
    calc (freq n)⁻¹ ^ 2 * ‖measCoeff μ n - measCoeff ν n‖ ^ 2
        ≤ (freq n)⁻¹ ^ 2 * ((2 * π)⁻¹ * min 2 (freq n * h)) ^ 2 := by gcongr
      _ = (2 * π)⁻¹ ^ 2 * ((freq n)⁻¹ ^ 2 * min 2 (freq n * h) ^ 2) := by ring
      _ ≤ (2 * π)⁻¹ ^ 2 * prof h n := by
        gcongr
        refine le_min ?_ ?_
        · have : min 2 (freq n * h) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hm0 (min_le_left _ _) 2
          calc (freq n)⁻¹ ^ 2 * min 2 (freq n * h) ^ 2 ≤ (freq n)⁻¹ ^ 2 * 2 ^ 2 := by gcongr
            _ = 4 / freq n ^ 2 := by field_simp; norm_num
        · have : min 2 (freq n * h) ^ 2 ≤ (freq n * h) ^ 2 :=
            pow_le_pow_left₀ hm0 (min_le_right _ _) 2
          calc (freq n)⁻¹ ^ 2 * min 2 (freq n * h) ^ 2 ≤ (freq n)⁻¹ ^ 2 * (freq n * h) ^ 2 := by
                gcongr
            _ = h ^ 2 := by field_simp
  have hsq : ‖ofMeasure neg_one_lt μ - ofMeasure neg_one_lt ν‖ ^ 2 ≤
      (2 * π)⁻¹ ^ 2 * (6 * h) := by
    rw [norm_sq_eq_tsum]
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun L => ?_
    calc ∑ n ∈ Finset.range L, ‖(ofMeasure neg_one_lt μ - ofMeasure neg_one_lt ν) n‖ ^ 2
        ≤ ∑ n ∈ Finset.range L, (2 * π)⁻¹ ^ 2 * prof h n := Finset.sum_le_sum fun n _ => hterm n
      _ = (2 * π)⁻¹ ^ 2 * ∑ n ∈ Finset.range L, prof h n := by rw [Finset.mul_sum]
      _ ≤ (2 * π)⁻¹ ^ 2 * (6 * h) := by
        gcongr
        exact sum_prof_le_six h h0 h1 L
  have hrhs : ((2 * π)⁻¹ * Real.sqrt 6 * Real.sqrt h) ^ 2 = (2 * π)⁻¹ ^ 2 * (6 * h) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h0]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (hrhs ▸ hsq)

/-- Hölder-`1/2` bound in `H^{-1}` valid for all `h ≥ 0`, under the coefficient hypothesis. -/
lemma norm_ofMeasure_sub_le_of_coeff' :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ ν : Measure Circ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (h : ℝ), 0 ≤ h →
      (∀ n, ‖measCoeff μ n - measCoeff ν n‖ ≤ (2 * π)⁻¹ * min 2 (freq n * h)) →
      ‖ofMeasure neg_one_lt μ - ofMeasure neg_one_lt ν‖ ≤ C * Real.sqrt h := by
  obtain ⟨C0, hC0⟩ := exists_norm_ofMeasure_le neg_one_lt
  have hC0n : 0 ≤ C0 := (norm_nonneg _).trans (hC0 (Measure.dirac (0 : Circ)))
  refine ⟨(2 * π)⁻¹ * Real.sqrt 6 + 2 * C0, by positivity, fun μ ν _ _ h h0 hΔ => ?_⟩
  by_cases h1 : h ≤ 1
  · refine (norm_ofMeasure_sub_le_of_coeff μ ν h h0 h1 hΔ).trans ?_
    have := Real.sqrt_nonneg h
    nlinarith [mul_nonneg hC0n this]
  · push Not at h1
    have hs : 1 ≤ Real.sqrt h := by rw [Real.one_le_sqrt]; exact h1.le
    calc _ ≤ ‖ofMeasure neg_one_lt μ‖ + ‖ofMeasure neg_one_lt ν‖ := norm_sub_le _ _
      _ ≤ C0 + C0 := add_le_add (hC0 μ) (hC0 ν)
      _ ≤ ((2 * π)⁻¹ * Real.sqrt 6 + 2 * C0) * Real.sqrt h := by
        have : 0 ≤ (2 * π)⁻¹ * Real.sqrt 6 := by positivity
        nlinarith

/-- **Dirac bound at level `-1`**: `‖δ_x - δ_y‖_{H^{-1}} ≤ C √|x - y|`. -/
theorem exists_norm_dirac_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
    ‖ofMeasure (s := -1) neg_one_lt (Measure.dirac (x : Circ)) -
        ofMeasure (s := -1) neg_one_lt (Measure.dirac (y : Circ))‖ ≤ C * Real.sqrt |x - y| := by
  obtain ⟨C, hC, hCb⟩ := norm_ofMeasure_sub_le_of_coeff'
  refine ⟨C, hC, fun x y => hCb _ _ _ (abs_nonneg _) fun n => ?_⟩
  rw [measCoeff_dirac, measCoeff_dirac, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_exp_sub_le n x y) (by positivity)

/-! ## Empirical vectors -/

/-- **Lift to vectors**: if `|x_j - y_j| ≤ h` for all `j`, then the empirical vectors are
`C √h`-close in `H^{-1}_d`. The constant is independent of `P`, `w`, `N`. -/
theorem exists_norm_empiricalVec_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (w : ℕ → Idx P.d)
    (N : ℕ) (hc : ∀ k, 0 < classCount P w N k) (x y : Fin N → ℝ) (h : ℝ),
    (∀ j, |x j - y j| ≤ h) →
    ‖(empiricalVec x hc).toHd P neg_one_lt - (empiricalVec y hc).toHd P neg_one_lt‖ ≤
      C * Real.sqrt h := by
  obtain ⟨C, hC, hCb⟩ := norm_ofMeasure_sub_le_of_coeff'
  refine ⟨C, hC, fun P w N hc x y h hxy => ?_⟩
  have h0 : 0 ≤ h := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have := hc ⟨0, by simp⟩
      simp [classCount] at this
    · exact (abs_nonneg _).trans (hxy ⟨0, hN⟩)
  -- coordinatewise estimate
  have hk : ∀ k, ‖ofMeasure neg_one_lt ((empiricalVec x hc).μ k) -
      ofMeasure neg_one_lt ((empiricalVec y hc).μ k)‖ ≤ C * Real.sqrt h := by
    intro k
    refine hCb _ _ h h0 fun n => ?_
    change ‖measCoeff (empirical P w N x k) n - measCoeff (empirical P w N y k) n‖ ≤ _
    rw [measCoeff_empirical, measCoeff_empirical, ← mul_sub, ← Finset.sum_sub_distrib]
    have hcard : (Finset.univ.filter (fun j : Fin N => w j = k)).card = classCount P w N k :=
      card_filter_fin_eq_classCount P w N k
    have hcpos : (0 : ℝ) < classCount P w N k := by exact_mod_cast hc k
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hsum : ‖∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k),
        (Complex.exp (((-(freq n * x j) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(freq n * y j) : ℝ) : ℂ) * Complex.I))‖ ≤
        classCount P w N k * min 2 (freq n * h) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => w j = k), min 2 (freq n * h) := by
            refine Finset.sum_le_sum fun j _ => (norm_exp_sub_le n (x j) (y j)).trans ?_
            exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (hxy j) (freq_pos n).le)
        _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    calc (2 * π)⁻¹ * (classCount P w N k : ℝ)⁻¹ * ‖∑ j ∈ _, _‖
        ≤ (2 * π)⁻¹ * (classCount P w N k : ℝ)⁻¹ * (classCount P w N k * min 2 (freq n * h)) := by
          gcongr
      _ = (2 * π)⁻¹ * min 2 (freq n * h) := by field_simp
  -- assemble in `H^{-1}_d`
  have hC2 : 0 ≤ C * Real.sqrt h := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hC2 two_ne_zero).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hkk : ∀ k, ‖((empiricalVec x hc).toHd P neg_one_lt -
      (empiricalVec y hc).toHd P neg_one_lt) k‖ ^ 2 ≤ P.lam k * (C * Real.sqrt h) ^ 2 := by
    intro k
    have e : ((empiricalVec x hc).toHd P neg_one_lt - (empiricalVec y hc).toHd P neg_one_lt) k =
        ((Real.sqrt (P.lam k) : ℝ) : ℂ) • (ofMeasure neg_one_lt ((empiricalVec x hc).μ k) -
          ofMeasure neg_one_lt ((empiricalVec y hc).μ k)) := by
      simp [ProbVec.toHd, smul_sub]
    have hl := P.lam_pos k
    rw [e, lp.norm_const_smul (p := 2) (by norm_num), mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hl.le]
    gcongr
    exact hk k
  calc _ ≤ ∑ k, P.lam k * (C * Real.sqrt h) ^ 2 := Finset.sum_le_sum fun k _ => hkk k
    _ = (C * Real.sqrt h) ^ 2 := by rw [← Finset.sum_mul, P.sum_lam, one_mul]

/-- The same estimate in terms of the sup norm on configurations. -/
theorem exists_norm_empiricalVec_sub_le' : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (w : ℕ → Idx P.d)
    (N : ℕ) (hc : ∀ k, 0 < classCount P w N k) (x y : Fin N → ℝ),
    ‖(empiricalVec x hc).toHd P neg_one_lt - (empiricalVec y hc).toHd P neg_one_lt‖ ≤
      C * Real.sqrt ‖x - y‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_empiricalVec_sub_le
  exact ⟨C, hC, fun P w N hc x y => hb P w N hc x y _ fun j => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j⟩

/-- **The process `μ_{N,t} ∈ H^{-1}_d`** [LP, (1.4), (2.4)]: if the lifted angles `φ` are
continuous in time, so is the vector of empirical measures in `H^{-1}_d`. -/
theorem continuous_empiricalVec (hc : ∀ k, 0 < classCount P w N k) {φ : ℝ≥0 → Fin N → ℝ}
    (hφ : Continuous φ) :
    Continuous fun t => (empiricalVec (φ t) hc).toHd P neg_one_lt := by
  obtain ⟨C, -, hb⟩ := exists_norm_empiricalVec_sub_le'
  refine continuous_iff_continuousAt.mpr fun t0 => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun t => C * Real.sqrt ‖φ t - φ t0‖) (𝓝 t0) (𝓝 0) := by
    have h1 : Tendsto (fun t => ‖φ t - φ t0‖) (𝓝 t0) (𝓝 0) := by
      have := ((hφ.tendsto t0).sub_const (φ t0)).norm
      simpa using this
    simpa using (h1.sqrt).const_mul C
  refine squeeze_zero (fun t => dist_nonneg) (fun t => ?_) hlim
  rw [dist_eq_norm]
  exact hb P w N hc _ _

/-- `x ↦ (empiricalVec x)` in `Hd` is continuous in the configuration `x` (Hölder-`1/2`). -/
theorem continuous_empiricalToHd (hc : ∀ k, 0 < classCount P w N k) :
    Continuous fun x : Fin N → ℝ => (empiricalVec x hc).toHd P neg_one_lt := by
  obtain ⟨C, -, hb⟩ := exists_norm_empiricalVec_sub_le'
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun x : Fin N → ℝ => C * Real.sqrt ‖x - x0‖) (𝓝 x0) (𝓝 0) := by
    have h1 : Tendsto (fun x : Fin N → ℝ => ‖x - x0‖) (𝓝 x0) (𝓝 0) := by
      have := ((continuous_id.tendsto x0).sub_const x0).norm
      simpa using this
    simpa using (h1.sqrt).const_mul C
  refine squeeze_zero (fun t => dist_nonneg) (fun t => ?_) hlim
  rw [dist_eq_norm]
  exact hb P w N hc _ _

end Kuramoto
