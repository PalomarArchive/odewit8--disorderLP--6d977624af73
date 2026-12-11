module

public import KuramotoLean.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Semi-explicit stationary profiles with `δ ≠ 0`

Luçon–Poquet, arXiv:1505.00497, (1.8)–(1.11).

For a frequency `ω₀`, a parameter `δ` and `x = 2Kr`, put `a = 2δω₀`. The unnormalised profile is
`S θ = exp(x cos θ + aθ) [(1 - e^{2πa}) ∫₀^θ e^{-x cos u - a u} du + e^{2πa} ∫₀^{2π} e^{-x cos u - a u} du]`.
We prove positivity, periodicity (values and derivatives), the stationary flux equation
`½ S' = S (δω₀ - (x/2) sin θ) + ½ (1 - e^{2πa})`, normalisation of `q = S / Z`, the reduction to the
von Mises density at `δ = 0`, and the reflection symmetry `q δ (-ω₀) x (2π - θ) = q δ ω₀ x θ`.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral

namespace Kuramoto

/-- The integral `F_a(θ) = ∫₀^θ exp(-x cos u - a u) du`. -/
noncomputable def Fa (a x θ : ℝ) : ℝ := ∫ u in (0 : ℝ)..θ, exp (-x * cos u - a * u)

/-- The profile `S` written in terms of `a = 2δω₀`. -/
noncomputable def Sa (a x θ : ℝ) : ℝ :=
  exp (x * cos θ + a * θ) * ((1 - exp (2 * π * a)) * Fa a x θ + exp (2 * π * a) * Fa a x (2 * π))

/-- The stationary profile `S δ ω₀ θ x` of [LP, (1.8)], with `4πδω₀ = 2π a`, `a = 2δω₀`. -/
noncomputable def S (δ ω₀ θ x : ℝ) : ℝ :=
  exp (x * cos θ + 2 * δ * ω₀ * θ) *
    ((1 - exp (4 * π * δ * ω₀)) * (∫ u in (0 : ℝ)..θ, exp (-x * cos u - 2 * δ * ω₀ * u)) +
      exp (4 * π * δ * ω₀) * (∫ u in (0 : ℝ)..(2 * π), exp (-x * cos u - 2 * δ * ω₀ * u)))

/-- The normalising constant `Z δ ω₀ x = ∫₀^{2π} S`. -/
noncomputable def Z (δ ω₀ x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π), S δ ω₀ θ x

/-- The normalised density `q = S / Z`. -/
noncomputable def q (δ ω₀ x θ : ℝ) : ℝ := S δ ω₀ θ x / Z δ ω₀ x

/-- `Ψ_δ(x)`-type functional: `∑ₖ λᵏ (∫₀^{2π} cos θ S(ω^k)) / Z(ω^k)`. -/
noncomputable def Ψδ (P : Params) (δ x : ℝ) : ℝ :=
  ∑ k, P.lam k * (∫ θ in (0 : ℝ)..(2 * π), cos θ * S δ (P.ω k) θ x) / Z δ (P.ω k) x

/-- `S` is `Sa` at `a = 2δω₀`. -/
theorem S_eq_Sa (δ ω₀ θ x : ℝ) : S δ ω₀ θ x = Sa (2 * δ * ω₀) x θ := by
  unfold S Sa Fa
  have : 2 * π * (2 * δ * ω₀) = 4 * π * δ * ω₀ := by ring
  rw [this]

lemma integrand_continuous (a x : ℝ) : Continuous fun u => exp (-x * cos u - a * u) := by
  fun_prop

lemma integrand_pos (a x u : ℝ) : 0 < exp (-x * cos u - a * u) := exp_pos _

lemma Fa_nonneg (a x : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ Fa a x θ :=
  integral_nonneg hθ fun _ _ => (exp_pos _).le

lemma Fa_pos (a x : ℝ) : 0 < Fa a x (2 * π) :=
  intervalIntegral_pos_of_pos ((integrand_continuous a x).intervalIntegrable _ _)
    (integrand_pos a x) (by positivity)

lemma Fa_le (a x : ℝ) {θ : ℝ} (_hθ : 0 ≤ θ) (hθ' : θ ≤ 2 * π) : Fa a x θ ≤ Fa a x (2 * π) := by
  have h := integral_add_adjacent_intervals
    ((integrand_continuous a x).intervalIntegrable (μ := volume) 0 θ)
    ((integrand_continuous a x).intervalIntegrable (μ := volume) θ (2 * π))
  have h2 : 0 ≤ ∫ u in θ..(2 * π), exp (-x * cos u - a * u) :=
    integral_nonneg hθ' fun _ _ => (exp_pos _).le
  unfold Fa
  linarith

/-- Derivative of `F_a`. -/
lemma Fa_hasDerivAt (a x θ : ℝ) : HasDerivAt (Fa a x) (exp (-x * cos θ - a * θ)) θ :=
  ((integrand_continuous a x).integral_hasStrictDerivAt 0 θ).hasDerivAt

/-- **Positivity** of the profile on `[0, 2π]` [LP, (1.8)]. -/
theorem Sa_pos (a x : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 2 * π) : 0 < Sa a x θ := by
  unfold Sa
  refine mul_pos (exp_pos _) ?_
  have h0 := Fa_nonneg a x hθ
  have h1 := Fa_le a x hθ hθ'
  have h2 := Fa_pos a x
  have hc := exp_pos (2 * π * a)
  rcases le_or_gt (exp (2 * π * a)) 1 with h | h
  · nlinarith
  · nlinarith

/-- **Positivity** of `S` on `[0, 2π]`. -/
theorem S_pos (δ ω₀ x : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 2 * π) : 0 < S δ ω₀ θ x := by
  rw [S_eq_Sa]; exact Sa_pos _ _ hθ hθ'

/-- `S` is the same function in `θ` for all real `θ`, and it is differentiable everywhere with
the explicit derivative below. -/
theorem Sa_hasDerivAt (a x θ : ℝ) :
    HasDerivAt (Sa a x) (Sa a x θ * (a - x * sin θ) + (1 - exp (2 * π * a))) θ := by
  have hg : HasDerivAt (fun θ => exp (x * cos θ + a * θ))
      (exp (x * cos θ + a * θ) * (x * (-sin θ) + a * 1)) θ :=
    (((hasDerivAt_cos θ).const_mul x).add ((hasDerivAt_id θ).const_mul a)).exp
  have hB : HasDerivAt (fun θ => (1 - exp (2 * π * a)) * Fa a x θ + exp (2 * π * a) * Fa a x (2 * π))
      ((1 - exp (2 * π * a)) * exp (-x * cos θ - a * θ)) θ := by
    simpa using ((Fa_hasDerivAt a x θ).const_mul (1 - exp (2 * π * a))).add_const
      (exp (2 * π * a) * Fa a x (2 * π))
  refine (hg.mul hB).congr_deriv ?_
  have e : exp (x * cos θ + a * θ) * exp (-x * cos θ - a * θ) = 1 := by
    rw [← exp_add]; simp
  unfold Sa
  linear_combination ((1 - exp (2 * π * a))) * e

theorem S_hasDerivAt (δ ω₀ x θ : ℝ) :
    HasDerivAt (fun θ => S δ ω₀ θ x)
      (S δ ω₀ θ x * (2 * δ * ω₀ - x * sin θ) + (1 - exp (4 * π * δ * ω₀))) θ := by
  have h := Sa_hasDerivAt (2 * δ * ω₀) x θ
  have e : 2 * π * (2 * δ * ω₀) = 4 * π * δ * ω₀ := by ring
  rw [e] at h
  simpa [S_eq_Sa, e] using h

/-- **Periodicity of values** [LP, (1.9)]: `S 0 = S 2π`. -/
theorem Sa_periodic_value (a x : ℝ) : Sa a x 0 = Sa a x (2 * π) := by
  unfold Sa
  have : cos (2 * π) = 1 := cos_two_pi
  simp only [this, cos_zero, Fa, integral_same]
  have hc := exp_pos (2 * π * a)
  have e2 : exp (x * 1 + a * (2 * π)) = exp x * exp (2 * π * a) := by
    rw [← exp_add]; congr 1; ring
  rw [e2]; ring_nf

/-- **Periodicity of values** for `S`. -/
theorem S_periodic_value (δ ω₀ x : ℝ) : S δ ω₀ 0 x = S δ ω₀ (2 * π) x := by
  rw [S_eq_Sa, S_eq_Sa]; exact Sa_periodic_value _ _

/-- **Periodicity of derivatives**: `S'(0) = S'(2π)`. -/
theorem S_periodic_deriv (δ ω₀ x : ℝ) :
    deriv (fun θ => S δ ω₀ θ x) 0 = deriv (fun θ => S δ ω₀ θ x) (2 * π) := by
  rw [(S_hasDerivAt δ ω₀ x 0).deriv, (S_hasDerivAt δ ω₀ x (2 * π)).deriv,
    S_periodic_value δ ω₀ x]
  simp

/-- **Stationary flux equation** [LP, (1.8)–(1.11)]: the derivative of `S` is
`S' = 2 S (δω₀ - (x/2) sin θ) + (1 - e^{2πa})`, i.e. `½ S' = S b + ½(1 - e^{2πa})`
with `b = δω₀ - (x/2) sin θ`. Valid for all `θ` (in particular on `(0, 2π)`). -/
theorem S_flux (δ ω₀ x θ : ℝ) :
    (1 / 2 : ℝ) * deriv (fun θ => S δ ω₀ θ x) θ =
      S δ ω₀ θ x * (δ * ω₀ - x / 2 * sin θ) + (1 / 2) * (1 - exp (4 * π * δ * ω₀)) := by
  rw [(S_hasDerivAt δ ω₀ x θ).deriv]; ring

/-- The flux `½ S' - S b` is constant (equal to `½(1 - e^{4πδω₀})`), hence has zero derivative. -/
theorem S_flux_const (δ ω₀ x θ : ℝ) :
    HasDerivAt (fun θ => (1 / 2 : ℝ) * deriv (fun θ => S δ ω₀ θ x) θ -
      S δ ω₀ θ x * (δ * ω₀ - x / 2 * sin θ)) 0 θ := by
  have : (fun θ => (1 / 2 : ℝ) * deriv (fun θ => S δ ω₀ θ x) θ -
      S δ ω₀ θ x * (δ * ω₀ - x / 2 * sin θ)) = fun _ => (1 / 2) * (1 - exp (4 * π * δ * ω₀)) := by
    funext t; rw [S_flux]; ring
  rw [this]; exact hasDerivAt_const _ _

/-- **Second-order form.** `S'` is differentiable with `S'' = S'(2b) + S(2b')`, i.e.
`½ S'' = (S b)'`, so `½ S'' - (S b)' = 0`: the stationary Fokker–Planck equation
`½ q'' - ∂θ(q (δω₀ - (x/2) sin θ)) = 0`, with `x = 2Kr`. Here the first-derivative function is
`S' = Sd`. -/
theorem S_second_order (δ ω₀ x θ : ℝ) :
    HasDerivAt (fun θ => deriv (fun θ => S δ ω₀ θ x) θ)
      (deriv (fun θ => S δ ω₀ θ x) θ * (2 * δ * ω₀ - x * sin θ) +
        S δ ω₀ θ x * (-x * cos θ)) θ ∧
    HasDerivAt (fun θ => S δ ω₀ θ x * (δ * ω₀ - x / 2 * sin θ))
      ((1 / 2 : ℝ) * (deriv (fun θ => S δ ω₀ θ x) θ * (2 * δ * ω₀ - x * sin θ) +
        S δ ω₀ θ x * (-x * cos θ))) θ := by
  have hd : (fun θ => deriv (fun θ => S δ ω₀ θ x) θ) =
      fun θ => S δ ω₀ θ x * (2 * δ * ω₀ - x * sin θ) + (1 - exp (4 * π * δ * ω₀)) := by
    funext t; exact (S_hasDerivAt δ ω₀ x t).deriv
  have hS := S_hasDerivAt δ ω₀ x θ
  have hf : HasDerivAt (fun θ => 2 * δ * ω₀ - x * sin θ) (-x * cos θ) θ := by
    simpa [mul_comm] using ((hasDerivAt_sin θ).const_mul x).const_sub (2 * δ * ω₀)
  have h1 : HasDerivAt (fun θ => S δ ω₀ θ x * (2 * δ * ω₀ - x * sin θ) + (1 - exp (4 * π * δ * ω₀)))
      (deriv (fun θ => S δ ω₀ θ x) θ * (2 * δ * ω₀ - x * sin θ) +
        S δ ω₀ θ x * (-x * cos θ)) θ := by
    have := (hS.mul hf).add_const (1 - exp (4 * π * δ * ω₀))
    rw [hS.deriv]
    exact this
  refine ⟨by rw [hd]; exact h1, ?_⟩
  have hb : HasDerivAt (fun θ => δ * ω₀ - x / 2 * sin θ) (-(x / 2) * cos θ) θ := by
    simpa [mul_comm] using ((hasDerivAt_sin θ).const_mul (x / 2)).const_sub (δ * ω₀)
  have := hS.mul hb
  convert this using 1
  rw [hS.deriv]; ring

/-- `S` is continuous in `θ`. -/
theorem S_continuous (δ ω₀ x : ℝ) : Continuous fun θ => S δ ω₀ θ x :=
  continuous_iff_continuousAt.2 fun θ => (S_hasDerivAt δ ω₀ x θ).continuousAt

/-- `Z` is positive. -/
theorem Z_pos (δ ω₀ x : ℝ) : 0 < Z δ ω₀ x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((S_continuous δ ω₀ x).intervalIntegrable _ _)
    (fun _ h => S_pos δ ω₀ x h.1.le h.2.le) (by positivity)

/-- `q` is positive on `[0, 2π]`. -/
theorem q_pos (δ ω₀ x : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 2 * π) : 0 < q δ ω₀ x θ :=
  div_pos (S_pos δ ω₀ x hθ hθ') (Z_pos δ ω₀ x)

/-- **Normalisation**: `∫₀^{2π} q = 1`. -/
theorem q_integral (δ ω₀ x : ℝ) : ∫ θ in (0 : ℝ)..(2 * π), q δ ω₀ x θ = 1 := by
  unfold q
  rw [intervalIntegral.integral_div]
  exact div_self (Z_pos δ ω₀ x).ne'

/-! ### Reduction at `δ = 0` -/

/-- `∫₀^{2π} exp(-x cos u) = ∫₀^{2π} exp(x cos u)`. -/
theorem integral_exp_neg_cos (x : ℝ) :
    ∫ u in (0 : ℝ)..(2 * π), exp (-x * cos u) = ∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) := by
  have h1 : ∀ u : ℝ, exp (-x * cos u) = exp (x * cos (u + π)) := by
    intro u; rw [cos_add_pi]; congr 1; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_add_right (fun v => exp (x * cos v)) π]
  have hper : Function.Periodic (fun v => exp (x * cos v)) (2 * π) := fun v => by
    simp [cos_periodic v]
  have := hper.intervalIntegral_add_eq π 0
  simp only [zero_add] at this
  simpa [add_comm, two_mul, add_assoc] using this

/-- **Reduction at `δ = 0`** [LP, (1.8)]: `S 0 ω₀ θ x = exp(x cos θ) ∫₀^{2π} exp(-x cos u) du`. -/
theorem S_zero (ω₀ θ x : ℝ) :
    S 0 ω₀ θ x = exp (x * cos θ) * ∫ u in (0 : ℝ)..(2 * π), exp (-x * cos u) := by
  simp [S]

/-- **Von Mises density**: `q 0 ω₀ x θ = exp(x cos θ) / ∫₀^{2π} exp(x cos u) du`,
independent of `ω₀`. -/
theorem q_zero (ω₀ x θ : ℝ) :
    q 0 ω₀ x θ = exp (x * cos θ) / ∫ u in (0 : ℝ)..(2 * π), exp (x * cos u) := by
  have hZ : Z 0 ω₀ x = (∫ u in (0 : ℝ)..(2 * π), exp (x * cos u)) *
      ∫ u in (0 : ℝ)..(2 * π), exp (-x * cos u) := by
    unfold Z
    simp_rw [S_zero]
    rw [intervalIntegral.integral_mul_const]
  have hpos : 0 < ∫ u in (0 : ℝ)..(2 * π), exp (-x * cos u) := by
    simpa [Fa] using Fa_pos 0 x
  unfold q
  rw [hZ, S_zero]
  have hI : (∫ u in (0 : ℝ)..(2 * π), exp (x * cos u)) ≠ 0 := by
    rw [← integral_exp_neg_cos]; exact hpos.ne'
  generalize (∫ u in (0 : ℝ)..(2 * π), exp (x * cos u)) = I at *
  generalize (∫ u in (0 : ℝ)..(2 * π), exp (-x * cos u)) = C at *
  field_simp

/-! ### Reflection symmetry -/

lemma Fa_neg_refl (a x θ : ℝ) :
    Fa (-a) x (2 * π) - Fa (-a) x (2 * π - θ) = exp (2 * π * a) * Fa a x θ := by
  unfold Fa
  rw [intervalIntegral.integral_interval_sub_left
    ((integrand_continuous (-a) x).intervalIntegrable (μ := volume) _ _)
    ((integrand_continuous (-a) x).intervalIntegrable (μ := volume) _ _)]
  have := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := θ) (fun u => exp (-x * cos u - -a * u)) (2 * π)
  simp only [sub_zero] at this
  rw [← this, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  simp only [cos_two_pi_sub]
  rw [← exp_add]; congr 1; ring

lemma Fa_neg_full (a x : ℝ) : Fa (-a) x (2 * π) = exp (2 * π * a) * Fa a x (2 * π) := by
  have := Fa_neg_refl a x (2 * π)
  simp only [sub_self] at this
  have h0 : Fa (-a) x 0 = 0 := by simp [Fa]
  linarith

/-- **Reflection**: `S_{-a}(2π - θ) · e^{2πa} = S_a(θ)`. -/
theorem Sa_refl (a x θ : ℝ) :
    Sa (-a) x (2 * π - θ) * exp (2 * π * a) = Sa a x θ := by
  have h1 := Fa_neg_refl a x θ
  have h2 := Fa_neg_full a x
  have hc := exp_pos (2 * π * a)
  have hF : Fa (-a) x (2 * π - θ) = exp (2 * π * a) * (Fa a x (2 * π) - Fa a x θ) := by
    linarith
  unfold Sa
  rw [hF, h2, cos_two_pi_sub]
  have e1 : exp (x * cos θ + -a * (2 * π - θ)) * exp (2 * π * a) = exp (x * cos θ + a * θ) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (2 * π * -a) * exp (2 * π * a) = 1 := by rw [← exp_add]; simp
  set c := exp (2 * π * a)
  set ci := exp (2 * π * -a)
  have : ci = c⁻¹ := by field_simp; linarith
  rw [this]
  rw [show exp (x * cos θ + -a * (2 * π - θ)) * ((1 - c⁻¹) * (c * (Fa a x (2 * π) - Fa a x θ)) +
      c⁻¹ * (c * Fa a x (2 * π))) * c =
      (exp (x * cos θ + -a * (2 * π - θ)) * c) * ((1 - c⁻¹) * (c * (Fa a x (2 * π) - Fa a x θ)) +
      c⁻¹ * (c * Fa a x (2 * π))) by ring, e1]
  field_simp
  ring

/-- Reflection for `S`: `S δ (-ω₀) x (2π - θ) = S δ ω₀ x θ / e^{4πδω₀}`. -/
theorem S_refl (δ ω₀ x θ : ℝ) :
    S δ (-ω₀) (2 * π - θ) x = S δ ω₀ θ x / exp (4 * π * δ * ω₀) := by
  have h := Sa_refl (2 * δ * ω₀) x θ
  have e : 2 * π * (2 * δ * ω₀) = 4 * π * δ * ω₀ := by ring
  rw [e] at h
  rw [S_eq_Sa, S_eq_Sa, ← h, show 2 * δ * -ω₀ = -(2 * δ * ω₀) by ring]
  field_simp

/-- **Reflection symmetry**: `q δ (-ω₀) x (2π - θ) = q δ ω₀ x θ`. -/
theorem q_refl (δ ω₀ x θ : ℝ) : q δ (-ω₀) x (2 * π - θ) = q δ ω₀ x θ := by
  have hZ : Z δ (-ω₀) x = Z δ ω₀ x / exp (4 * π * δ * ω₀) := by
    unfold Z
    have := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := 2 * π) (fun θ => S δ (-ω₀) θ x) (2 * π)
    simp only [sub_self, sub_zero] at this
    rw [← this]
    simp_rw [S_refl]
    rw [intervalIntegral.integral_div]
  unfold q
  rw [S_refl, hZ]
  have := exp_pos (4 * π * δ * ω₀)
  have := Z_pos δ ω₀ x
  field_simp

/-- For each `ω₀`, `∫ sin θ q(ω₀)` is odd in `ω₀`. -/
theorem integral_sin_q_neg (δ ω₀ x : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), sin θ * q δ (-ω₀) x θ =
      -∫ θ in (0 : ℝ)..(2 * π), sin θ * q δ ω₀ x θ := by
  have := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := 2 * π) (fun θ => sin θ * q δ (-ω₀) x θ) (2 * π)
  simp only [sub_self, sub_zero] at this
  rw [← this, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [q_refl, sin_two_pi_sub]
  ring

/-- **Vanishing sine moment**: `∑ₖ λᵏ ∫ sin θ q(ω^k) = 0`, by the symmetry of `P`. -/
theorem sum_lam_integral_sin_q (P : Params) (δ x : ℝ) :
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), sin θ * q δ (P.ω k) x θ = 0 := by
  set f : Idx P.d → ℝ := fun k => P.lam k * ∫ θ in (0 : ℝ)..(2 * π), sin θ * q δ (P.ω k) x θ
  have hneg : ∀ k, f (Idx.neg k) = - f k := by
    intro k
    simp only [f, P.lam_neg, P.ω_neg, integral_sin_q_neg]
    ring
  let e : Idx P.d ≃ Idx P.d :=
    ⟨Idx.neg, Idx.neg, fun k => Subtype.ext (by simp [Idx.neg]),
      fun k => Subtype.ext (by simp [Idx.neg])⟩
  have h1 : ∑ k, f (e k) = ∑ k, f k := Equiv.sum_comp e f
  have h2 : ∑ k, f (e k) = - ∑ k, f k := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => hneg k
  linarith

end Kuramoto
