module

public import KuramotoLean.AppendixE

/-!
# The kernel of `L₀*` at `δ = 0` (T1-4): proof of `Ladj0Ker1`

Direct ODE proof (no Hilbert-space theory).  With `ρₖ = q₀ ∂vₖ` the equation `L₀* v = c` becomes
`ρₖ' = 2 q₀ (cₖ + J_c ρ̄)`, `ρ̄ = ∑ λₖ ρₖ`, because `½ q₀' + q₀ (J∗ q₀) = 0`.
Integrating (periodicity) and testing against `cos` (integration by parts) gives
`c = -K r B`, `B (1 - K (1 - r²)) = 0` with `B = ∫ sin ρ̄`; the Bessel inequality
`2K Ψ'(2Kr) < 1` (`two_mul_deriv_Ψ_lt_one`) is exactly `K(1 - r²) < 1`.  Hence `c = B = 0`,
`ρ̄ = (A/r) q₀ + const`, and `∫ ∂v = 0` fixes the constant.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto
namespace SpecKer

lemma sper_sin : SPer sin := ⟨fun _ => Real.contDiff_sin, Real.sin_periodic⟩
lemma sper_cos : SPer cos := ⟨fun _ => Real.contDiff_cos, Real.cos_periodic⟩

lemma hasDerivAt_q0 (K r θ : ℝ) :
    HasDerivAt (q0LP K r) (-(2 * K * r) * sin θ * q0LP K r θ) θ := by
  have e : q0LP K r = fun θ => exp (2 * K * r * cos θ) / Zvm (2 * K * r) := rfl
  rw [e]
  refine ((((hasDerivAt_cos θ).const_mul (2 * K * r)).exp).div_const (Zvm (2 * K * r))).congr_deriv ?_
  show _ = _ * (exp (2 * K * r * cos θ) / Zvm (2 * K * r))
  ring

lemma int3 {g1 g2 g3 : ℝ → ℝ} (h1 : Continuous g1) (h2 : Continuous g2) (h3 : Continuous g3)
    (a b c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), (a * g1 θ + b * g2 θ + c * g3 θ) =
      a * (∫ θ in (0 : ℝ)..(2 * π), g1 θ) + b * (∫ θ in (0 : ℝ)..(2 * π), g2 θ) +
        c * (∫ θ in (0 : ℝ)..(2 * π), g3 θ) := by
  rw [intervalIntegral.integral_add (((h1.intervalIntegrable _ _)).const_mul a |>.add ((h2.intervalIntegrable _ _).const_mul b))
    ((h3.intervalIntegrable _ _).const_mul c),
    intervalIntegral.integral_add ((h1.intervalIntegrable _ _).const_mul a) ((h2.intervalIntegrable _ _).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

section moments

variable {K r : ℝ}

lemma int_q : ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ = 1 := by
  have := q_integral 0 0 (2 * K * r)
  simpa [q_zero_eq_q0LP] using this

lemma int_q_sin (hx : 2 * K * r ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * sin θ = 0 := by
  have h := integral_sin_q0 K r hx
  have e : ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * sin θ = ∫ θ in (0 : ℝ)..(2 * π), sin θ * q0LP K r θ :=
    intervalIntegral.integral_congr fun θ _ => mul_comm _ _
  rw [e]; exact h

lemma int_q_cos (hfix : r = Ψ (2 * K * r)) :
    ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * cos θ = r := by
  have h := integral_cos_q0 K r hfix
  have e : ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * cos θ = ∫ θ in (0 : ℝ)..(2 * π), cos θ * q0LP K r θ :=
    intervalIntegral.integral_congr fun θ _ => mul_comm _ _
  rw [e]; exact h

lemma deriv_q0 (θ : ℝ) : _root_.deriv (q0LP K r) θ = -(2 * K * r) * sin θ * q0LP K r θ :=
  (hasDerivAt_q0 K r θ).deriv

/-- `∫ q sin cos = 0`. -/
lemma int_q_sin_cos (hx : 2 * K * r ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * (sin θ * cos θ) = 0 := by
  have h := SPer.integral_deriv_mul (sper_q0LP K r) sper_cos
  have e1 : ∀ θ, _root_.deriv (q0LP K r) θ * cos θ = (-(2 * K * r)) * (q0LP K r θ * (sin θ * cos θ)) := fun θ => by
    rw [deriv_q0]; ring
  have e2 : ∀ θ, q0LP K r θ * _root_.deriv cos θ = -(q0LP K r θ * sin θ) := fun θ => by
    rw [Real.deriv_cos']; ring
  simp_rw [e1, e2] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, int_q_sin hx] at h
  have : (-(2 * K * r)) * ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * (sin θ * cos θ) = 0 := by
    simpa using h
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (by linarith) hx
  · exact h0

/-- `2Kr ∫ q sin² = r`. -/
lemma int_q_sin_sq (hfix : r = Ψ (2 * K * r)) :
    (2 * K * r) * ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * (sin θ * sin θ) = r := by
  have h := SPer.integral_deriv_mul (sper_q0LP K r) sper_sin
  have e1 : ∀ θ, _root_.deriv (q0LP K r) θ * sin θ = (-(2 * K * r)) * (q0LP K r θ * (sin θ * sin θ)) := fun θ => by
    rw [deriv_q0]; ring
  have e2 : ∀ θ, q0LP K r θ * _root_.deriv sin θ = q0LP K r θ * cos θ := fun θ => by
    rw [Real.deriv_sin]
  simp_rw [e1, e2] at h
  rw [intervalIntegral.integral_const_mul, int_q_cos hfix] at h
  linarith

lemma int_q_cos_sq (hfix : r = Ψ (2 * K * r)) :
    (2 * K * r) * ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * (cos θ * cos θ) = 2 * K * r - r := by
  have e : ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * (cos θ * cos θ) =
      ∫ θ in (0 : ℝ)..(2 * π), (q0LP K r θ - q0LP K r θ * (sin θ * sin θ)) :=
    intervalIntegral.integral_congr fun θ _ => by
      have := sin_sq_add_cos_sq θ
      nlinarith [q0LP_pos K r θ]
  rw [e, intervalIntegral.integral_sub (f := fun θ => q0LP K r θ)
    (g := fun θ => q0LP K r θ * (sin θ * sin θ)) ((continuous_q0LP K r).intervalIntegrable _ _)
    (((continuous_q0LP K r).mul (continuous_sin.mul continuous_sin)).intervalIntegrable _ _),
    int_q, mul_sub, int_q_sin_sq hfix]
  ring

lemma int_inv_q : ∫ θ in (0 : ℝ)..(2 * π), (q0LP K r θ)⁻¹ = Zvm (2 * K * r) ^ 2 := by
  have e : ∀ θ, (q0LP K r θ)⁻¹ = Zvm (2 * K * r) * exp (-(2 * K * r) * cos θ) := fun θ => by
    unfold q0LP
    rw [inv_div, div_eq_mul_inv, ← exp_neg]; congr 2; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, sq]
  congr 1
  have hp : Function.Periodic (fun u => exp ((2 * K * r) * cos u)) (2 * π) := fun u => by
    simp [cos_add_two_pi]
  have h1 := hp.intervalIntegral_add_eq π 0
  have h2 : ∫ u in (0 : ℝ)..(2 * π), exp (-(2 * K * r) * cos u) =
      ∫ u in (0 : ℝ)..(2 * π), exp ((2 * K * r) * cos (u + π)) := by
    congr 1; funext u; rw [cos_add_pi]; congr 1; ring
  have h1' : ∫ x in π..π + 2 * π, exp ((2 * K * r) * cos x) =
      ∫ x in (0 : ℝ)..2 * π, exp ((2 * K * r) * cos x) := by simpa using h1
  rw [h2, intervalIntegral.integral_comp_add_right (fun u => exp ((2 * K * r) * cos u)) π]
  have e3 : 2 * π + π = π + 2 * π := by ring
  simp only [zero_add]
  rw [e3, h1']; rfl


/-- The Bessel input: `K (1 - r²) < 1` at the fixed point. -/
lemma K_one_sub_lt (hK : 0 < K) (hr : 0 < r) (hfix : r = Ψ (2 * K * r)) : K * (1 - r ^ 2) < 1 := by
  have h1 := two_mul_deriv_Ψ_lt_one hK hr hfix
  have hx : 2 * K * r ≠ 0 := by positivity
  rw [(hasDerivAt_Ψ hx).deriv, ← hfix] at h1
  have e : 2 * K * (1 - r / (2 * K * r) - r ^ 2) = 2 * K * (1 - r ^ 2) - 1 := by
    field_simp
    ring
  rw [e] at h1
  linarith

/-- **Core ODE lemma.** `σ' = 2 q₀ (c + J_c σ)`, `∫ σ/q₀ = 0` ⇒ `c = 0`, `σ = κ (q₀ - 2π/Z₀²)`. -/
theorem core (hK : 0 < K) (hr : 0 < r) (hfix : r = Ψ (2 * K * r)) {σ : ℝ → ℝ} (hσ : SPer σ) {c : ℝ}
    (h : ∀ θ, _root_.deriv σ θ = 2 * q0LP K r θ * (c + Jc K σ θ))
    (hm : ∫ θ in (0 : ℝ)..(2 * π), σ θ / q0LP K r θ = 0) :
    c = 0 ∧ ∃ κ : ℝ, ∀ θ, σ θ = κ * (q0LP K r θ - 2 * π / Zvm (2 * K * r) ^ 2) := by
  have hx : 2 * K * r ≠ 0 := by positivity
  have hq := continuous_q0LP K r
  set A := ∫ t in (0 : ℝ)..(2 * π), cos t * σ t with hA
  set B := ∫ t in (0 : ℝ)..(2 * π), sin t * σ t with hB
  have hd : ∀ θ, _root_.deriv σ θ = (2 * c) * q0LP K r θ + (-2 * K * A) * (q0LP K r θ * sin θ) +
      (2 * K * B) * (q0LP K r θ * cos θ) := fun θ => by
    rw [h, Jc_eq K hσ.cont]; ring
  have hq1 := int_q (K := K) (r := r)
  have hqs := int_q_sin hx (K := K) (r := r)
  have hqc := int_q_cos hfix
  -- (1) integrate
  have e1 : (2 * c) * 1 + (-2 * K * A) * 0 + (2 * K * B) * r = 0 := by
    have e0 := hσ.integral_deriv
    simp_rw [hd] at e0
    have := int3 (g1 := fun θ => q0LP K r θ) (g2 := fun θ => q0LP K r θ * sin θ)
      (g3 := fun θ => q0LP K r θ * cos θ) hq (hq.mul continuous_sin) (hq.mul continuous_cos)
      (2 * c) (-2 * K * A) (2 * K * B)
    rw [hq1, hqs, hqc] at this
    rw [← this]; exact e0
  -- (2) test against cos
  have e2 : B = (2 * c) * r + (-2 * K * A) * 0 + (2 * K * B) * (1 - r / (2 * K * r)) := by
    have h0 := SPer.integral_deriv_mul sper_cos hσ
    have hn : ∀ θ, _root_.deriv cos θ * σ θ = -(sin θ * σ θ) := fun θ => by
      rw [Real.deriv_cos']; ring
    simp_rw [hn] at h0
    rw [intervalIntegral.integral_neg, ← hB] at h0
    have h3 : ∀ θ, cos θ * _root_.deriv σ θ = (2 * c) * (q0LP K r θ * cos θ) +
        (-2 * K * A) * (q0LP K r θ * (sin θ * cos θ)) + (2 * K * B) * (q0LP K r θ * (cos θ * cos θ)) :=
      fun θ => by rw [hd]; ring
    simp_rw [h3] at h0
    rw [int3 (g1 := fun θ => q0LP K r θ * cos θ) (g2 := fun θ => q0LP K r θ * (sin θ * cos θ))
      (g3 := fun θ => q0LP K r θ * (cos θ * cos θ)) (hq.mul continuous_cos)
      (hq.mul (continuous_sin.mul continuous_cos))
      (hq.mul (continuous_cos.mul continuous_cos)), hqc, int_q_sin_cos hx] at h0
    have h4 := int_q_cos_sq hfix (K := K) (r := r)
    have h5 : ∫ θ in (0 : ℝ)..(2 * π), q0LP K r θ * (cos θ * cos θ) = 1 - r / (2 * K * r) := by
      apply mul_left_cancel₀ hx
      rw [mul_sub, h4]; field_simp
    rw [h5] at h0
    linarith
  have hKr := K_one_sub_lt hK hr hfix
  have hrr : r / (2 * K * r) = 1 / (2 * K) := by field_simp
  rw [hrr] at e2
  have hB0 : B = 0 := by
    have hc : c = -K * B * r := by linarith
    have : B * (K * (1 - r ^ 2) - 1) = 0 := by
      rw [hc] at e2
      field_simp at e2
      nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h0
    · linarith
  have hc0 : c = 0 := by
    have : c = -K * B * r := by linarith
    rw [this, hB0]; ring
  refine ⟨hc0, A / r, ?_⟩
  -- (3) σ - (A/r) q is constant
  have hder : ∀ θ, HasDerivAt (fun θ => σ θ - (A / r) * q0LP K r θ) 0 θ := fun θ => by
    refine ((hσ.hasDerivAt θ).sub ((hasDerivAt_q0 K r θ).const_mul (A / r))).congr_deriv ?_
    rw [hd, hc0, hB0]
    field_simp
    ring
  have hconst : ∀ θ, σ θ - (A / r) * q0LP K r θ = σ 0 - (A / r) * q0LP K r 0 := fun θ =>
    is_const_of_deriv_eq_zero (f := fun θ => σ θ - (A / r) * q0LP K r θ)
      (fun θ => (hder θ).differentiableAt) (fun θ => (hder θ).deriv) θ 0
  set α := σ 0 - (A / r) * q0LP K r 0
  have hσe : ∀ θ, σ θ = (A / r) * q0LP K r θ + α := fun θ => by linarith [hconst θ]
  -- (4) mean
  have hqne : ∀ θ, q0LP K r θ ≠ 0 := fun θ => (q0LP_pos K r θ).ne'
  have hinv : Continuous fun θ => (q0LP K r θ)⁻¹ := hq.inv₀ hqne
  have hm' : ∫ θ in (0 : ℝ)..(2 * π), σ θ / q0LP K r θ =
      ∫ θ in (0 : ℝ)..(2 * π), (A / r + α * (q0LP K r θ)⁻¹) :=
    intervalIntegral.integral_congr fun θ _ => by
      rw [hσe θ]; field_simp [hqne θ]
  rw [hm', intervalIntegral.integral_add (by simp) ((hinv.intervalIntegrable _ _).const_mul α),
    intervalIntegral.integral_const_mul, int_inv_q] at hm
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
  have hZ := Zvm_pos (2 * K * r)
  obtain ⟨Z, hZ'⟩ : ∃ Z, Z = Zvm (2 * K * r) := ⟨_, rfl⟩
  rw [← hZ'] at hm hZ ⊢
  intro θ
  rw [hσe θ]
  have hZ2 : Z ^ 2 ≠ 0 := by positivity
  have hα : α = -(A / r) * (2 * π) / Z ^ 2 := by
    rw [eq_div_iff hZ2]; linarith
  rw [hα]; ring

end moments
end SpecKer

open SpecKer in
/-- **`Ladj0Ker1`** (the 1-D kernel of `L₀*` modulo constants at `δ = 0`), proved by the ODE
argument above, for `K > 1` and `r₀` the positive fixed point. -/
theorem ladj0Ker1 (P : Params) {r₀ : ℝ} (hK : 0 < P.K) (hr : 0 < r₀)
    (hfix : r₀ = Ψ (2 * P.K * r₀)) : Ladj0Ker1 P r₀ := by
  intro v hv ⟨c, hc⟩
  have hx : 2 * P.K * r₀ ≠ 0 := by positivity
  set q := q0LP P.K r₀ with hqdef
  have hqs : SPer q := sper_q0LP P.K r₀
  have hqv : ∀ k, qvec P 0 (2 * P.K * r₀) k = q := fun k => by
    funext θ; exact q_zero_eq_q0LP _ _ _ _
  have hJs : ∀ θ, Jstar P (qvec P 0 (2 * P.K * r₀)) θ = -P.K * (sin θ * r₀) := fun θ => by
    have e : ∀ j, Jc P.K (qvec P 0 (2 * P.K * r₀) j) θ = -P.K * (sin θ * r₀) := fun j => by
      rw [hqv, Jc_eq P.K (continuous_q0LP P.K r₀), integral_cos_q0 P.K r₀ hfix, integral_sin_q0 P.K r₀ hx]
      ring
    unfold Jstar
    simp only [e]
    rw [← Finset.sum_mul, P.sum_lam, one_mul]
  set ρ : Idx P.d → ℝ → ℝ := fun k θ => q θ * _root_.deriv (v k) θ with hρdef
  have hρ : ∀ k, SPer (ρ k) := fun k => hqs.mul (hv k).deriv
  set ρb : ℝ → ℝ := fun θ => ∑ i, P.lam i * ρ i θ with hρb
  have hρbs : SPer ρb := SPer.sum _ fun i _ => (SPer.const _).mul (hρ i)
  have hinner : (fun t => ∑ i, P.lam i * (qvec P 0 (2 * P.K * r₀) i t * _root_.deriv (v i) t)) = ρb := by
    funext t; simp only [hqv, hρb, hρdef]
  -- the ODE for each class
  have hode : ∀ k θ, _root_.deriv (ρ k) θ = 2 * q θ * (c k + Jc P.K ρb θ) := fun k θ => by
    have hd := (hqs.hasDerivAt θ).mul ((hv k).deriv.hasDerivAt θ)
    have e := hc k θ
    unfold Ladj at e
    rw [hJs, hinner] at e
    have e' : _root_.deriv (_root_.deriv (v k)) θ =
        2 * (c k + Jc P.K ρb θ + P.K * (sin θ * r₀) * _root_.deriv (v k) θ) := by
      linarith [e]
    have : _root_.deriv (ρ k) θ = _root_.deriv q θ * _root_.deriv (v k) θ +
        q θ * _root_.deriv (_root_.deriv (v k)) θ := hd.deriv
    rw [this, e', SpecKer.deriv_q0]; ring
  have hodeb : ∀ θ, _root_.deriv ρb θ = 2 * q θ * ((∑ i, P.lam i * c i) + Jc P.K ρb θ) := fun θ => by
    have hs : HasDerivAt ρb (∑ i, P.lam i * _root_.deriv (ρ i) θ) θ :=
      HasDerivAt.fun_sum fun i _ => ((hρ i).hasDerivAt θ).const_mul (P.lam i)
    rw [hs.deriv]
    simp_rw [hode]
    have h1 : ∀ i, P.lam i * (2 * q θ * (c i + Jc P.K ρb θ)) =
        2 * q θ * (P.lam i * c i) + (2 * q θ * Jc P.K ρb θ) * P.lam i := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_lam]
    ring
  have hqpos : ∀ θ, 0 < q θ := fun θ => q0LP_pos _ _ θ
  have hqcont : Continuous q := continuous_q0LP _ _
  have hmean_k : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), ρ k θ / q θ = 0 := fun k => by
    have e : ∀ θ, ρ k θ / q θ = _root_.deriv (v k) θ := fun θ => by
      simp only [hρdef]; field_simp [(hqpos θ).ne']
    simp_rw [e]; exact (hv k).integral_deriv
  have hmean_b : ∫ θ in (0 : ℝ)..(2 * π), ρb θ / q θ = 0 := by
    have e : ∀ θ, ρb θ / q θ = ∑ i, P.lam i * _root_.deriv (v i) θ := fun θ => by
      simp only [hρb, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hρdef]; field_simp [(hqpos θ).ne']
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (((hv i).deriv.cont).const_mul _).intervalIntegrable _ _)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, (hv i).integral_deriv, mul_zero]
  obtain ⟨hcb, κ, hκ⟩ := SpecKer.core hK hr hfix hρbs hodeb hmean_b
  refine ⟨κ, fun k θ => ?_⟩
  -- the class `k` coincides with the average
  have hd : ∀ θ, _root_.deriv (fun θ => ρ k θ - ρb θ) θ = (2 * c k) * q θ := fun θ => by
    rw [(((hρ k).hasDerivAt θ).fun_sub (hρbs.hasDerivAt θ)).deriv, hode, hodeb, hcb]; ring
  have hck : c k = 0 := by
    have h0 := ((hρ k).sub hρbs).integral_deriv
    simp_rw [hd] at h0
    rw [intervalIntegral.integral_const_mul, int_q] at h0
    linarith
  have hconst : ∀ θ, ρ k θ - ρb θ = ρ k 0 - ρb 0 := fun θ =>
    is_const_of_deriv_eq_zero (f := fun θ => ρ k θ - ρb θ)
      (((hρ k).sub hρbs).differentiable) (fun θ => by rw [hd, hck]; ring) θ 0
  have he0 : ρ k 0 - ρb 0 = 0 := by
    have hinv : Continuous fun θ => (q θ)⁻¹ := hqcont.inv₀ fun θ => (hqpos θ).ne'
    have h1 : ∫ θ in (0 : ℝ)..(2 * π), (ρ k θ / q θ - ρb θ / q θ) =
        (ρ k 0 - ρb 0) * Zvm (2 * P.K * r₀) ^ 2 := by
      rw [← SpecKer.int_inv_q (K := P.K) (r := r₀), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [← hconst θ]; ring
    rw [intervalIntegral.integral_sub (f := fun θ => ρ k θ / q θ) (g := fun θ => ρb θ / q θ)
      (((hρ k).cont.div hqcont fun θ => (hqpos θ).ne').intervalIntegrable _ _)
      ((hρbs.cont.div hqcont fun θ => (hqpos θ).ne').intervalIntegrable _ _), hmean_k k, hmean_b,
      sub_zero] at h1
    have hZ := Zvm_pos (2 * P.K * r₀)
    have : (ρ k 0 - ρb 0) * Zvm (2 * P.K * r₀) ^ 2 = 0 := h1.symm
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (by positivity)
  have hρk : ρ k θ = ρb θ := by linarith [hconst θ]
  have : _root_.deriv (v k) θ = ρ k θ / q θ := by
    simp only [hρdef]; field_simp [(hqpos θ).ne']
  rw [this, hρk, hκ θ]
  unfold wder
  have hZ := (Zvm_pos (2 * P.K * r₀)).ne'
  rw [hqdef] at this ⊢
  have hqn := (q0LP_pos P.K r₀ θ).ne'
  field_simp

end Kuramoto
