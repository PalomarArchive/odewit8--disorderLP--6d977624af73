module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Modified Bessel functions and the stationary state without disorder

Luçon–Poquet, arXiv:1505.00497, §1.5.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace Kuramoto

/-- Auxiliary moment integral `∫₀^{2π} cos^n θ · exp (x cos θ) dθ`. -/
def Jmom (n : ℕ) (x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * π, cos θ ^ n * exp (x * cos θ)

/-- `Jmom n` has derivative `Jmom (n+1)` (differentiation under the integral). -/
lemma hasDerivAt_Jmom (n : ℕ) (x₀ : ℝ) :
    HasDerivAt (Jmom n) (Jmom (n + 1) x₀) x₀ := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) (2 * π)))
    (F := fun x θ => cos θ ^ n * exp (x * cos θ))
    (F' := fun x θ => cos θ ^ (n + 1) * exp (x * cos θ))
    (x₀ := x₀) (s := Metric.ball x₀ 1) (bound := fun _ => exp (|x₀| + 1))
    (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun x => by fun_prop)
    (by
      refine Continuous.integrableOn_Ioc ?_
      fun_prop)
    (by fun_prop)
    (by
      refine Eventually.of_forall fun θ x hx => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have h1 : |cos θ| ≤ 1 := abs_cos_le_one θ
      have h2 : x * cos θ ≤ |x₀| + 1 := by
        calc x * cos θ ≤ |x * cos θ| := le_abs_self _
          _ = |x| * |cos θ| := abs_mul _ _
          _ ≤ |x| * 1 := by gcongr
          _ ≤ |x₀| + 1 := by
            have := abs_sub_abs_le_abs_sub x x₀
            rw [mul_one]; linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos (exp_pos _)]
      calc |cos θ| ^ (n + 1) * exp (x * cos θ) ≤ 1 * exp (|x₀| + 1) := by
            gcongr
            exact pow_le_one₀ (abs_nonneg _) h1
        _ = _ := one_mul _)
    (by simp)
    (Eventually.of_forall fun θ x _ => by
      have h := (((hasDerivAt_id x).mul_const (cos θ)).exp).const_mul (cos θ ^ n)
      refine h.congr_deriv ?_
      simp only [id_eq, pow_succ]
      ring)
  have e : ∀ (m : ℕ) (y : ℝ), Jmom m y =
      ∫ θ in Ioc (0 : ℝ) (2 * π), cos θ ^ m * exp (y * cos θ) := fun m y => by
    simp only [Jmom]
    exact intervalIntegral.integral_of_le (by positivity)
  have e' : Jmom n = fun y => ∫ θ in Ioc (0 : ℝ) (2 * π), cos θ ^ n * exp (y * cos θ) :=
    funext (e n)
  rw [e', e]
  exact key.2

/-- `I0 x = (2π)⁻¹ ∫₀^{2π} exp (x cos θ) dθ`, the modified Bessel function of order `0`. -/
def I0 (x : ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, exp (x * cos θ)

/-- `I1 x = (2π)⁻¹ ∫₀^{2π} cos θ exp (x cos θ) dθ`, the modified Bessel function of order `1`. -/
def I1 (x : ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cos θ * exp (x * cos θ)

/-- The ratio `Ψ = I1 / I0`. -/
def Ψ (x : ℝ) : ℝ := I1 x / I0 x

/-- `I0` in terms of `Jmom`. -/
lemma I0_eq (x : ℝ) : I0 x = (2 * π)⁻¹ * Jmom 0 x := by simp [I0, Jmom]

/-- `I1` in terms of `Jmom`. -/
lemma I1_eq (x : ℝ) : I1 x = (2 * π)⁻¹ * Jmom 1 x := by simp [I1, Jmom]

/-- `I0` is positive. -/
lemma I0_pos (x : ℝ) : 0 < I0 x := by
  unfold I0
  refine mul_pos (by positivity) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun θ _ => exp_pos _)
    (by positivity)
  exact (by fun_prop : Continuous fun θ : ℝ => exp (x * cos θ)).intervalIntegrable _ _

/-- `I1 0 = 0`. -/
lemma I1_zero : I1 0 = 0 := by simp [I1]

/-- `I0' = I1`. -/
lemma hasDerivAt_I0 (x : ℝ) : HasDerivAt I0 (I1 x) x := by
  have h := (hasDerivAt_Jmom 0 x).const_mul (2 * π)⁻¹
  have e : I0 = fun y => (2 * π)⁻¹ * Jmom 0 y := funext I0_eq
  rw [e, I1_eq]
  exact h

/-- `I1' = (2π)⁻¹ ∫ cos² θ exp(x cos θ)`. -/
lemma hasDerivAt_I1_mom (x : ℝ) : HasDerivAt I1 ((2 * π)⁻¹ * Jmom 2 x) x := by
  have h := (hasDerivAt_Jmom 1 x).const_mul (2 * π)⁻¹
  have e : I1 = fun y => (2 * π)⁻¹ * Jmom 1 y := funext I1_eq
  rw [e]
  exact h

/-- Integration by parts: `x ∫ sin² θ e^{x cos θ} = ∫ cos θ e^{x cos θ}`. -/
lemma sin_sq_mom (x : ℝ) :
    x * ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 2 * exp (x * cos θ) = Jmom 1 x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 2 * π) (u := sin) (u' := cos)
    (v := fun θ => exp (x * cos θ))
    (v' := fun θ => exp (x * cos θ) * (x * -sin θ))
    (fun θ _ => hasDerivAt_sin θ)
    (fun θ _ => by
      have := ((hasDerivAt_cos θ).const_mul x).exp
      exact this)
    (by exact (by fun_prop : Continuous cos).intervalIntegrable _ _)
    (by exact (by fun_prop : Continuous fun θ : ℝ => exp (x * cos θ) * (x * -sin θ)).intervalIntegrable _ _)
  simp only [sin_zero, sin_two_pi, zero_mul, sub_self, zero_sub] at h
  have h2 : ∫ θ in (0 : ℝ)..2 * π, sin θ * (exp (x * cos θ) * (x * -sin θ))
      = -(x * ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 2 * exp (x * cos θ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; ext θ; ring
  rw [h2] at h
  unfold Jmom
  have h' := neg_inj.mp h
  rw [h']
  congr 1; ext θ; simp only [pow_one]

/-- `∫ cos² e = ∫ e - ∫ sin² e`. -/
lemma Jmom_two (x : ℝ) :
    Jmom 2 x = Jmom 0 x - ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 2 * exp (x * cos θ) := by
  unfold Jmom
  rw [← intervalIntegral.integral_sub]
  · congr 1; ext θ; have := sin_sq_add_cos_sq θ; simp only [pow_zero, one_mul]
    have h2 : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith
    rw [h2]; ring
  · exact (by fun_prop : Continuous fun θ : ℝ => cos θ ^ 0 * exp (x * cos θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ => sin θ ^ 2 * exp (x * cos θ)).intervalIntegrable _ _

/-- For `x ≠ 0`, `I1' = I0 - I1 / x`. -/
lemma hasDerivAt_I1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt I1 (I0 x - I1 x / x) x := by
  refine (hasDerivAt_I1_mom x).congr_deriv ?_
  rw [Jmom_two, I0_eq, I1_eq]
  have := sin_sq_mom x
  have h3 : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 2 * exp (x * cos θ) = Jmom 1 x / x := by
    field_simp; linarith
  rw [h3]; field_simp

/-- A continuous nonnegative function that is positive on a subinterval has positive integral. -/
lemma integral_pos_of_nonneg {f : ℝ → ℝ} (hc : Continuous f) (hnn : ∀ θ, 0 ≤ f θ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π)
    (hpos : ∀ θ ∈ Ioo a b, 0 < f θ) : 0 < ∫ θ in (0 : ℝ)..2 * π, f θ := by
  have i : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => hc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 a) (i a (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (i a b) (i b (2 * π))]
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..a, f θ := intervalIntegral.integral_nonneg ha (fun θ _ => hnn θ)
  have h2 : 0 < ∫ θ in a..b, f θ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (i a b) hpos hab
  have h3 : 0 ≤ ∫ θ in b..2 * π, f θ := intervalIntegral.integral_nonneg hb (fun θ _ => hnn θ)
  linarith

/-- `I0 - I1 = (2π)⁻¹ ∫ (1 - cos θ) e^{x cos θ}`. -/
lemma I0_sub_I1_eq (x : ℝ) :
    I0 x - I1 x = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (1 - cos θ) * exp (x * cos θ) := by
  unfold I0 I1
  rw [← mul_sub, ← intervalIntegral.integral_sub]
  · congr 1; exact intervalIntegral.integral_congr (fun θ _ => by ring)
  · exact (by fun_prop : Continuous fun θ : ℝ => exp (x * cos θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ => cos θ * exp (x * cos θ)).intervalIntegrable _ _

/-- `I0 + I1 = (2π)⁻¹ ∫ (1 + cos θ) e^{x cos θ}`. -/
lemma I0_add_I1_eq (x : ℝ) :
    I0 x + I1 x = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (1 + cos θ) * exp (x * cos θ) := by
  unfold I0 I1
  rw [← mul_add, ← intervalIntegral.integral_add]
  · congr 1; exact intervalIntegral.integral_congr (fun θ _ => by ring)
  · exact (by fun_prop : Continuous fun θ : ℝ => exp (x * cos θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ => cos θ * exp (x * cos θ)).intervalIntegrable _ _

/-- `I1 < I0`. -/
lemma I1_lt_I0 (x : ℝ) : I1 x < I0 x := by
  have : 0 < I0 x - I1 x := by
    rw [I0_sub_I1_eq]
    refine mul_pos (by positivity) (integral_pos_of_nonneg (by fun_prop)
      (fun θ => mul_nonneg (by linarith [cos_le_one θ]) (exp_pos _).le) le_rfl
      (by positivity : (0 : ℝ) < 2 * π) le_rfl (fun θ hθ => ?_))
    refine mul_pos ?_ (exp_pos _)
    have : cos θ < 1 := by
      refine lt_of_le_of_ne (cos_le_one θ) fun h => ?_
      have := (cos_eq_one_iff_of_lt_of_lt (x := θ) (by linarith [hθ.1, pi_pos])
        (by linarith [hθ.2])).mp h
      linarith [hθ.1]
    linarith
  linarith

/-- `-I0 < I1`. -/
lemma neg_I0_lt_I1 (x : ℝ) : -I0 x < I1 x := by
  have : 0 < I0 x + I1 x := by
    rw [I0_add_I1_eq]
    refine mul_pos (by positivity) (integral_pos_of_nonneg (a := 0) (b := π) (by fun_prop)
      (fun θ => mul_nonneg (by linarith [neg_one_le_cos θ]) (exp_pos _).le) le_rfl
      pi_pos (by linarith [pi_pos]) (fun θ hθ => ?_))
    refine mul_pos ?_ (exp_pos _)
    have : cos π < cos θ := cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
    rw [cos_pi] at this
    linarith
  linarith

/-- `|Ψ x| < 1`. -/
lemma abs_Ψ_lt_one (x : ℝ) : |Ψ x| < 1 := by
  have h0 := I0_pos x
  rw [abs_lt]
  constructor
  · unfold Ψ
    rw [lt_div_iff₀ h0]
    linarith [neg_I0_lt_I1 x]
  · unfold Ψ
    rw [div_lt_one h0]
    exact I1_lt_I0 x

/-- `I1 x = (2π)⁻¹ ∫ cos θ (e^{x cos θ} - 1)`. -/
lemma I1_eq_sub (x : ℝ) :
    I1 x = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, cos θ * (exp (x * cos θ) - 1) := by
  unfold I1
  congr 1
  have : ∀ θ : ℝ, cos θ * (exp (x * cos θ) - 1) = cos θ * exp (x * cos θ) - cos θ :=
    fun θ => by ring
  simp only [this]
  rw [intervalIntegral.integral_sub]
  · simp
  · exact (by fun_prop : Continuous fun θ : ℝ => cos θ * exp (x * cos θ)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ => cos θ).intervalIntegrable _ _

/-- `I1 x > 0` for `x > 0`. -/
lemma I1_pos {x : ℝ} (hx : 0 < x) : 0 < I1 x := by
  rw [I1_eq_sub]
  refine mul_pos (by positivity) (integral_pos_of_nonneg (a := 0) (b := π / 2) (by fun_prop)
    (fun θ => ?_) le_rfl (by linarith [pi_pos]) (by linarith [pi_pos]) (fun θ hθ => ?_))
  · rcases le_total 0 (cos θ) with h | h
    · exact mul_nonneg h (sub_nonneg.2 (one_le_exp (mul_nonneg hx.le h)))
    · exact mul_nonneg_of_nonpos_of_nonpos h
        (sub_nonpos.2 (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hx.le h)))
  · have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    exact mul_pos hc (sub_pos.2 (one_lt_exp_iff.2 (mul_pos hx hc)))

/-- `Ψ x > 0` for `x > 0`. -/
lemma Ψ_pos {x : ℝ} (hx : 0 < x) : 0 < Ψ x := div_pos (I1_pos hx) (I0_pos x)

/-- Riccati equation: `Ψ' = 1 - Ψ / x - Ψ²` for `x ≠ 0`. -/
lemma hasDerivAt_Ψ {x : ℝ} (hx : x ≠ 0) : HasDerivAt Ψ (1 - Ψ x / x - Ψ x ^ 2) x := by
  have h := (hasDerivAt_I1 hx).div (hasDerivAt_I0 x) (I0_pos x).ne'
  refine h.congr_deriv ?_
  have := (I0_pos x).ne'
  unfold Ψ
  field_simp

/-- `Ψ` is continuous. -/
lemma continuous_Ψ : Continuous Ψ := by
  have h1 : Continuous I1 := continuous_iff_continuousAt.2 fun x => (hasDerivAt_I1_mom x).continuousAt
  have h0 : Continuous I0 := continuous_iff_continuousAt.2 fun x => (hasDerivAt_I0 x).continuousAt
  exact h1.div h0 fun x => (I0_pos x).ne'

/-- The Amos-type comparison function `y x = x / (1 + √(1 + x²))`. -/
def amosY (x : ℝ) : ℝ := x / (1 + √(1 + x ^ 2))

/-- `√(1 + x²) > 0`. -/
lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- `√(1 + x²)² = 1 + x²`. -/
lemma sq_sqrt_one_add_sq (x : ℝ) : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `√(1 + x²) > 1` for `x > 0`. -/
lemma one_lt_sqrt_one_add_sq {x : ℝ} (hx : 0 < x) : 1 < √(1 + x ^ 2) := by
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith

/-- Derivative of `amosY`. -/
lemma hasDerivAt_amosY (x : ℝ) :
    HasDerivAt amosY (1 / (√(1 + x ^ 2) * (1 + √(1 + x ^ 2)))) x := by
  have hs := sqrt_one_add_sq_pos x
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have h2 := (h1.sqrt (by positivity)).const_add 1
  have h3 := (hasDerivAt_id x).div h2 (by positivity)
  refine h3.congr_deriv ?_
  have e := sq_sqrt_one_add_sq x
  simp only [id_eq]
  field_simp
  nlinarith [e]

/-- `y² + 2 y / x = 1` for `x > 0`. -/
lemma amosY_sq_add {x : ℝ} (hx : 0 < x) : amosY x ^ 2 + 2 * amosY x / x = 1 := by
  have hs := sqrt_one_add_sq_pos x
  have e := sq_sqrt_one_add_sq x
  unfold amosY
  field_simp
  nlinarith [e]

/-- `y x / x = 1 / (1 + √(1 + x²))` for `x > 0`. -/
lemma amosY_div {x : ℝ} (hx : 0 < x) : amosY x / x = 1 / (1 + √(1 + x ^ 2)) := by
  have hs := sqrt_one_add_sq_pos x
  unfold amosY
  field_simp

/-- `amosY` is positive on `(0, ∞)`. -/
lemma amosY_pos {x : ℝ} (hx : 0 < x) : 0 < amosY x := by
  unfold amosY
  have hs := sqrt_one_add_sq_pos x
  positivity

/-- `amosY` is continuous. -/
lemma continuous_amosY : Continuous amosY :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_amosY x).continuousAt

/-- Amos-type lower bound: `Ψ x > x / (1 + √(1 + x²))` for `x > 0`. -/
theorem amos_lt_Ψ {x : ℝ} (hx : 0 < x) : amosY x < Ψ x := by
  set G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (Ψ t + amosY t) with hG
  have hcont : Continuous fun t => Ψ t + amosY t := continuous_Ψ.add continuous_amosY
  have hGd : ∀ x, HasDerivAt G (Ψ x + amosY x) x := fun x =>
    (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hGd x).continuousAt
  set φ : ℝ → ℝ := fun x => x * exp (G x) * (Ψ x - amosY x) with hφ
  have hφc : Continuous φ :=
    ((continuous_id.mul (continuous_exp.comp hGc)).mul (continuous_Ψ.sub continuous_amosY))
  have hφd : ∀ x : ℝ, 0 < x → HasDerivAt φ
      (x * exp (G x) * (amosY x / x - 1 / (√(1 + x ^ 2) * (1 + √(1 + x ^ 2))))) x := by
    intro x hx
    have h := (((hasDerivAt_id x).mul ((hGd x).exp)).mul
      ((hasDerivAt_Ψ hx.ne').sub (hasDerivAt_amosY x)))
    refine h.congr_deriv ?_
    have hy := amosY_sq_add hx
    clear h
    have hx0 : x ≠ 0 := hx.ne'
    simp only [id_eq, Pi.mul_apply, Pi.sub_apply]
    generalize amosY x = Y at *
    generalize Ψ x = P at *
    generalize (1 / (√(1 + x ^ 2) * (1 + √(1 + x ^ 2)))) = yd at *
    have hu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination (-(x * exp (G x))) * hy - (exp (G x) * (P - Y)) * hu
  have hpos : ∀ x : ℝ, 0 < x →
      0 < x * exp (G x) * (amosY x / x - 1 / (√(1 + x ^ 2) * (1 + √(1 + x ^ 2)))) := by
    intro x hx
    have hs := one_lt_sqrt_one_add_sq hx
    have : 1 / (√(1 + x ^ 2) * (1 + √(1 + x ^ 2))) < amosY x / x := by
      rw [amosY_div hx]
      apply one_div_lt_one_div_of_lt (by linarith)
      nlinarith
    have := sub_pos.2 this
    positivity
  have hmono : StrictMonoOn φ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hφc.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hφd x hx).deriv]
    exact hpos x hx
  have h0 : φ 0 = 0 := by simp [hφ]
  have := hmono (Set.mem_Ici.2 le_rfl) (le_of_lt hx : (0:ℝ) ≤ x) hx
  rw [h0] at this
  have hpe : 0 < x * exp (G x) := by positivity
  have : 0 < Ψ x - amosY x := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hpe.le hneg
    simp only [hφ] at *
    linarith
  linarith

/-- `Ψ' < Ψ / x` for `x > 0`. -/
theorem deriv_Ψ_lt {x : ℝ} (hx : 0 < x) : deriv Ψ x < Ψ x / x := by
  rw [(hasDerivAt_Ψ hx.ne').deriv]
  have h1 := amos_lt_Ψ hx
  have h2 := amosY_pos hx
  have h3 := amosY_sq_add hx
  have h4 : amosY x ^ 2 < Ψ x ^ 2 := by gcongr
  have h5 : 2 * amosY x / x < 2 * Ψ x / x := by gcongr
  have : Ψ x / x + Ψ x / x = 2 * Ψ x / x := by ring
  linarith

/-- `x ↦ Ψ x / x` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_Ψ_div : StrictAntiOn (fun x => Ψ x / x) (Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => Ψ x / x)
      ((deriv Ψ x * x - Ψ x * 1) / x ^ 2) x := fun x hx => by
    have := (hasDerivAt_Ψ hx.ne').div (hasDerivAt_id' x) hx.ne'
    rw [(hasDerivAt_Ψ hx.ne').deriv]
    exact this
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun x hx => ?_
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    have := deriv_Ψ_lt hx
    have h2 : deriv Ψ x * x < Ψ x := by
      have := mul_lt_mul_of_pos_right this hx
      rwa [div_mul_cancel₀ _ hx.ne'] at this
    have : deriv Ψ x * x - Ψ x * 1 < 0 := by linarith
    exact div_neg_of_neg_of_pos this (pow_pos hx 2)

/-- `I0 0 = 1`. -/
lemma I0_zero : I0 0 = 1 := by
  simp [I0]
  field_simp

/-- `I1' (0) = 1/2`. -/
lemma hasDerivAt_I1_zero : HasDerivAt I1 (1 / 2) 0 := by
  refine (hasDerivAt_I1_mom 0).congr_deriv ?_
  have : Jmom 2 0 = π := by
    simp only [Jmom, zero_mul, exp_zero, mul_one]
    rw [integral_cos_sq]
    simp
  rw [this]
  field_simp

/-- `Ψ x / x → 1/2` as `x → 0⁺`. -/
theorem tendsto_Ψ_div_zero : Tendsto (fun x => Ψ x / x) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (slope I1 0) (𝓝[≠] 0) (𝓝 (1 / 2)) :=
    hasDerivAt_iff_tendsto_slope.1 hasDerivAt_I1_zero
  have h1' : Tendsto (slope I1 0) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    h1.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have h0 : Continuous I0 :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_I0 x).continuousAt
  have h0' : Tendsto I0 (𝓝[>] 0) (𝓝 1) := by
    rw [← I0_zero]; exact h0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have := h1'.div h0' one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [slope_def_field, Ψ, I1_zero]
  field_simp

/-- `Ψ x / x → 0` as `x → ∞`. -/
theorem tendsto_Ψ_div_top : Tendsto (fun x => Ψ x / x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
    ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (div_pos (Ψ_pos hx) hx).le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← one_div]
    exact div_le_div_of_nonneg_right (abs_lt.1 (abs_Ψ_lt_one x)).2.le hx.le

/-- `Ψ x / x < 1/2` for `x > 0`. -/
theorem Ψ_div_lt_half {x : ℝ} (hx : 0 < x) : Ψ x / x < 1 / 2 := by
  have h1 : Ψ x / x < Ψ (x / 2) / (x / 2) :=
    strictAntiOn_Ψ_div (by simpa using hx) (by simpa using (half_pos hx)) (by linarith)
  have h2 : Ψ (x / 2) / (x / 2) ≤ 1 / 2 := by
    refine ge_of_tendsto tendsto_Ψ_div_zero ?_
    filter_upwards [Ioc_mem_nhdsGT (half_pos hx)] with y hy
    exact (strictAntiOn_Ψ_div.antitoneOn (by simpa using hy.1) (by simpa using half_pos hx) hy.2)
  linarith

/-- The fixed-point equation `r = Ψ (2 K r)` rewritten as `Ψ x / x = 1 / (2K)` with `x = 2 K r`. -/
lemma Ψ_fixed_iff {K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    r = Ψ (2 * K * r) ↔ Ψ (2 * K * r) / (2 * K * r) = 1 / (2 * K) := by
  have : 2 * K * r ≠ 0 := by positivity
  have : K ≠ 0 := hK.ne'
  constructor
  · intro h; rw [← h]; field_simp
  · intro h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have h2 : Ψ (2 * K * r) * (2 * K) = r * (2 * K) := by linarith
    exact (mul_right_cancel₀ (by positivity) h2).symm

/-- For `0 < K ≤ 1` there is no nontrivial solution of `r = Ψ (2 K r)`. -/
theorem no_fixed_point_of_le_one {K : ℝ} (hK : 0 < K) (hK1 : K ≤ 1) :
    ¬ ∃ r : ℝ, 0 < r ∧ r = Ψ (2 * K * r) := by
  rintro ⟨r, hr, h⟩
  have h1 := (Ψ_fixed_iff hK hr).1 h
  have h2 := Ψ_div_lt_half (by positivity : 0 < 2 * K * r)
  rw [h1] at h2
  have : 1 / 2 ≤ 1 / (2 * K) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  linarith

/-- For `K > 1` the equation `r = Ψ (2 K r)` has a unique positive solution. -/
theorem existsUnique_fixed_point {K : ℝ} (hK : 1 < K) :
    ∃! r : ℝ, 0 < r ∧ r = Ψ (2 * K * r) := by
  have hK0 : 0 < K := by linarith
  set c : ℝ := 1 / (2 * K) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 / 2 := by
    rw [hc]; apply one_div_lt_one_div_of_lt (by norm_num); linarith
  obtain ⟨x1, hx1c, hx1⟩ := (((tendsto_order.1 tendsto_Ψ_div_zero).1 c hc1).and
    self_mem_nhdsWithin).exists
  obtain ⟨x2, hx2, hx2c⟩ := (((eventually_gt_atTop x1).and
    ((tendsto_order.1 tendsto_Ψ_div_top).2 c hc0)).exists)
  have hx1' : (0 : ℝ) < x1 := hx1
  have hcont : ContinuousOn (fun x => Ψ x / x) (Icc x1 x2) := fun x hx =>
    (continuous_Ψ.continuousAt.div continuousAt_id (by simp; linarith [hx.1])).continuousWithinAt
  obtain ⟨x, hxI, hxc⟩ := intermediate_value_Icc' hx2.le hcont ⟨hx2c.le, hx1c.le⟩
  have hxpos : 0 < x := by linarith [hxI.1]
  refine ⟨x / (2 * K), ⟨by positivity, ?_⟩, ?_⟩
  · have e : 2 * K * (x / (2 * K)) = x := by field_simp
    rw [e]
    simp only at hxc
    rw [hc] at hxc
    field_simp at hxc ⊢
    linarith
  · rintro r ⟨hr, h⟩
    have h1 := (Ψ_fixed_iff hK0 hr).1 h
    have hxc' : Ψ x / x = 1 / (2 * K) := hxc
    have : 2 * K * r = x :=
      strictAntiOn_Ψ_div.injOn (by simpa using (by positivity : 0 < 2 * K * r))
        (by simpa using hxpos) (h1.trans hxc'.symm)
    field_simp
    linarith

/-- At the fixed point, `2 K Ψ'(2 K r) < 1`. -/
theorem two_mul_deriv_Ψ_lt_one {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (h : r = Ψ (2 * K * r)) :
    2 * K * deriv Ψ (2 * K * r) < 1 := by
  have h1 := deriv_Ψ_lt (by positivity : 0 < 2 * K * r)
  have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * K)
  have : 2 * K * (Ψ (2 * K * r) / (2 * K * r)) = 1 := by
    rw [← h]; field_simp
  linarith

end Kuramoto
