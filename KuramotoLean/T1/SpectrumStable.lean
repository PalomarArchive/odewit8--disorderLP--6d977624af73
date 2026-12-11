module

public import KuramotoLean.T1.SpectrumKer
public import KuramotoLean.T1.SpectrumBessel

/-!
# BGP Prop. `stable` at `δ = 0` (T1-4): the Dirichlet-form inequality

For continuous `u` on the circle with `∫u = 0`, `E = ∫ u²/q₀`, `a = ∫ cos u`, `b = ∫ sin u`, and
the Dirichlet form `D(u) = ½E - K (a² + b²)` ([BGP, (eq:cD)]), we prove
`D(u) ≥ (1 - K(1-r²)) (E - 2K b²)`,
where `2K b² = ‖u_{1/2}‖²_{L²_{1/q₀}}` is the squared norm of the projection on `q₀ sin ∝ q₀'`.
This replaces BGP's Lemmas `decomp`/`prestable` by one Gram (Bessel) inequality in
`span(q₀, q₀ cos, q₀ sin) ⊂ L²_{1/q₀}`: its Gram determinant is `Ψ'(2Kr) = 1 - 1/(2K) - r²`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto
namespace SpecKer

variable {K r : ℝ}

/-- The Gram (Bessel) inequality in `L²_{1/q₀}` against `s q₀ + t q₀ cos + w q₀ sin`. -/
lemma gram_test (hK : 0 < K) (hr : 0 < r) (hfix : r = Ψ (2 * K * r)) {u : ℝ → ℝ}
    (hu : Continuous u) (hu0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) (s t w : ℝ) :
    0 ≤ (∫ θ in (0 : ℝ)..(2 * π), u θ ^ 2 / q0LP K r θ)
      - 2 * (t * (∫ θ in (0 : ℝ)..(2 * π), cos θ * u θ) + w * (∫ θ in (0 : ℝ)..(2 * π), sin θ * u θ))
      + (s ^ 2 + 2 * s * t * r + t ^ 2 * (1 - 1 / (2 * K)) + w ^ 2 * (1 / (2 * K))) := by
  have hx : 2 * K * r ≠ 0 := by positivity
  have hq := continuous_q0LP K r
  have hqp := q0LP_pos K r
  set φ : ℝ → ℝ := fun θ => s + t * cos θ + w * sin θ with hφ
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), (u θ - q0LP K r θ * φ θ) ^ 2 / q0LP K r θ :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => (div_nonneg (sq_nonneg _) (hqp θ).le)
  have e : ∀ θ, (u θ - q0LP K r θ * φ θ) ^ 2 / q0LP K r θ =
      u θ ^ 2 / q0LP K r θ - 2 * (s * u θ + t * (cos θ * u θ) + w * (sin θ * u θ)) +
        (s ^ 2 * q0LP K r θ + (2 * s * t) * (q0LP K r θ * cos θ) + (2 * s * w) * (q0LP K r θ * sin θ)
          + t ^ 2 * (q0LP K r θ * (cos θ * cos θ)) + (2 * t * w) * (q0LP K r θ * (sin θ * cos θ))
          + w ^ 2 * (q0LP K r θ * (sin θ * sin θ))) := fun θ => by
    have := (hqp θ).ne'
    simp only [hφ]; field_simp; ring
  simp_rw [e] at hnn
  have ci : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 (2 * π) :=
    fun h => h.intervalIntegrable _ _
  have c1 : Continuous fun θ => u θ ^ 2 / q0LP K r θ := (hu.pow 2).div hq fun θ => (hqp θ).ne'
  have c2 : Continuous fun θ => s * u θ + t * (cos θ * u θ) + w * (sin θ * u θ) := by fun_prop
  have c3 : Continuous fun θ => s ^ 2 * q0LP K r θ + (2 * s * t) * (q0LP K r θ * cos θ) +
      (2 * s * w) * (q0LP K r θ * sin θ) + t ^ 2 * (q0LP K r θ * (cos θ * cos θ)) +
      (2 * t * w) * (q0LP K r θ * (sin θ * cos θ)) + w ^ 2 * (q0LP K r θ * (sin θ * sin θ)) := by
    fun_prop
  rw [intervalIntegral.integral_add ((ci c1).sub ((ci c2).const_mul 2)) (ci c3),
    intervalIntegral.integral_sub (ci c1) ((ci c2).const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun θ => s * u θ + t * (cos θ * u θ)) (g := fun θ => w * (sin θ * u θ))
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (f := fun θ => s * u θ) (g := fun θ => t * (cos θ * u θ))
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hu0] at hnn
  -- the quadratic part
  have hQ : ∫ θ in (0 : ℝ)..(2 * π), (s ^ 2 * q0LP K r θ + (2 * s * t) * (q0LP K r θ * cos θ) +
      (2 * s * w) * (q0LP K r θ * sin θ) + t ^ 2 * (q0LP K r θ * (cos θ * cos θ)) +
      (2 * t * w) * (q0LP K r θ * (sin θ * cos θ)) + w ^ 2 * (q0LP K r θ * (sin θ * sin θ))) =
      s ^ 2 + 2 * s * t * r + t ^ 2 * (1 - 1 / (2 * K)) + w ^ 2 * (1 / (2 * K)) := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_q, int_q_cos hfix, int_q_sin hx, int_q_sin_cos hx]
    have h1 := int_q_cos_sq hfix (K := K) (r := r)
    have h2 := int_q_sin_sq hfix (K := K) (r := r)
    have hr' : r ≠ 0 := hr.ne'
    have hK' : K ≠ 0 := hK.ne'
    have h1' : ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * (cos θ * cos θ) = 1 - 1 / (2 * K) := by
      apply mul_left_cancel₀ hx; rw [mul_sub, h1]; field_simp
    have h2' : ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * (sin θ * sin θ) = 1 / (2 * K) := by
      apply mul_left_cancel₀ hx; rw [h2]; field_simp
    rw [h1', h2']; ring
  rw [hQ] at hnn
  have hc : ∫ θ in (0 : ℝ)..(2 * π), cos θ * u θ = ∫ θ in (0 : ℝ)..(2 * π), cos θ * u θ := rfl
  linarith

/-- **BGP Prop. `stable` (δ = 0, function level).** -/
theorem dirichlet_stable (hK : 0 < K) (hr : 0 < r) (hfix : r = Ψ (2 * K * r)) {u : ℝ → ℝ}
    (hu : Continuous u) (hu0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0) :
    (1 - K * (1 - r ^ 2)) *
        ((∫ θ in (0 : ℝ)..(2 * π), u θ ^ 2 / q0LP K r θ) -
          2 * K * (∫ θ in (0 : ℝ)..(2 * π), sin θ * u θ) ^ 2) ≤
      (1 / 2) * (∫ θ in (0 : ℝ)..(2 * π), u θ ^ 2 / q0LP K r θ) -
        K * ((∫ θ in (0 : ℝ)..(2 * π), cos θ * u θ) ^ 2 + (∫ θ in (0 : ℝ)..(2 * π), sin θ * u θ) ^ 2) := by
  set E := ∫ θ in (0 : ℝ)..(2 * π), u θ ^ 2 / q0LP K r θ
  set a := ∫ θ in (0 : ℝ)..(2 * π), cos θ * u θ
  set b := ∫ θ in (0 : ℝ)..(2 * π), sin θ * u θ
  set g := 1 - 1 / (2 * K) - r ^ 2 with hg
  have hKp := SpecBessel.half_lt_K_one_sub hK hr hfix
  have hg0 : 0 < g := by
    have : 0 < 2 * K * g := by
      have e : 2 * K * g = 2 * K * (1 - r ^ 2) - 1 := by rw [hg]; field_simp; ring
      linarith
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by simpa using h
  have hg1 : K * (1 - r ^ 2) < 1 := K_one_sub_lt hK hr hfix
  -- test vector t = a/g, s = -r t, w = 2K b
  have h := gram_test hK hr hfix hu hu0 (-r * (a / g)) (a / g) (2 * K * b)
  have e : (-r * (a / g)) ^ 2 + 2 * (-r * (a / g)) * (a / g) * r + (a / g) ^ 2 * (1 - 1 / (2 * K)) +
      (2 * K * b) ^ 2 * (1 / (2 * K)) = a ^ 2 / g + 2 * K * b ^ 2 := by
    have : 1 - 1 / (2 * K) = g + r ^ 2 := by rw [hg]; ring
    rw [this]; field_simp; ring
  have e2 : 2 * ((a / g) * a + (2 * K * b) * b) = 2 * (a ^ 2 / g + 2 * K * b ^ 2) := by
    field_simp
  have hE : a ^ 2 / g + 2 * K * b ^ 2 ≤ E := by
    have h' : 0 ≤ E - 2 * ((a / g) * a + (2 * K * b) * b) + (a ^ 2 / g + 2 * K * b ^ 2) := by
      rw [← e]; exact h
    rw [e2] at h'; linarith
  have hag : a ^ 2 ≤ g * (E - 2 * K * b ^ 2) := by
    have : a ^ 2 / g ≤ E - 2 * K * b ^ 2 := by linarith
    rwa [div_le_iff₀ hg0, mul_comm] at this
  have hc : 1 - K * (1 - r ^ 2) = 1 / 2 - K * g := by rw [hg]; field_simp; ring
  rw [hc]
  nlinarith [mul_pos hK hg0]

end SpecKer
end Kuramoto
