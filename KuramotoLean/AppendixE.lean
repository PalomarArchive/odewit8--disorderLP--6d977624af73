module

public import KuramotoLean.Drift

/-!
# Appendix E of Luçon–Poquet: the explicit `p_0` at `δ = 0`

Proof of `P0Explicit` ([LP, proof of Lemma `lem:exp proj p`]) from the one spectral fact that is not
a computation: the kernel of `L*_0 = A*` (modulo constants) is one-dimensional.

Steps (classification):
* computation / IBP: `p_0(∂U) = (4π)⁻¹ ∑λ ∫ v₀ ∂U` (`pCLM_funH`), normalisation `∑λ ∫ v₀ ∂q = 4π`,
  integration by parts, evaluation of `∑λ ∫ (1 - 2π/(Z₀² q₀)) ∂_θ q₀`;
* spectral (isolated as `Ladj0Ker1`): `ker A*/constants = ℝ · w`, `w' = 1 - 2π/(Z₀² q₀)`.
  [LP] derives it from the self-adjointness of `A` in `H^{-1}_{1/q₀}` and the simplicity of the
  eigenvalue `0` (Prop. `A_self_adjoint`); the paper then uses `p_0 = ⟨∂q, ·⟩_{-1,1/q₀}/‖∂q‖²`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto

variable {P : Params}

/-- The derivative of the kernel element `w` of `A*`: `1 - 2π/(Z₀² q₀)`. -/
def wder (K r₀ θ : ℝ) : ℝ := 1 - 2 * π / (Zvm (2 * K * r₀) ^ 2 * q0LP K r₀ θ)

/-- **The missing spectral fact** (one-dimensionality of `ker A*` modulo constants, with
generator `w`, `w' = wder`): every smooth `v` with `A* v` constant in each class has `v'ᵏ = κ w'`. -/
def Ladj0Ker1 (P : Params) (r₀ : ℝ) : Prop :=
  ∀ v : Idx P.d → ℝ → ℝ, SmoothPer P v →
    (∃ c : Idx P.d → ℝ, ∀ k θ, Ladj P 0 (qvec P 0 (2 * P.K * r₀)) v k θ = c k) →
    ∃ κ : ℝ, ∀ k θ, _root_.deriv (v k) θ = κ * wder P.K r₀ θ

namespace LinearInputsFor

variable {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} (I : LinearInputsFor P δ r hr V)

/-- `p_0` on mean-zero smooth data: `p(funH (-1) W) = (4π)⁻¹ ∑λ ∫ v₀ W`. -/
lemma pCLM_funH {W : Idx P.d → ℝ → ℝ} (hW : SmoothPer P W)
    (hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), W k θ = 0) :
    I.prof.pCLM (-1) 0 (funH P (-1) W hW) =
      (4 * π)⁻¹ * ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), I.v0c k θ * W k θ := by
  have h := inner_funH_funH' (P := P) hW I.v0c_smooth I.v0c_mean
  rw [ProfileData.pCLM_apply, rotH_zero, neg_neg, I.v0_eq, ← I.funH_v0c]
  simp only [ContinuousLinearMap.id_apply]
  rw [re_inner_Hd, real_inner_comm]
  have hπ : (4 * π) ≠ 0 := by positivity
  have h2 : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), I.v0c k θ * W k θ =
      ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), W k θ * I.v0c k θ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; congr 1; funext θ; ring
  rw [h2, ← h]
  field_simp

/-- Normalisation `∑λ ∫ v₀ ∂_θ q = 4π` (from `pdq`). -/
lemma pairing_dq :
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), I.v0c k θ *
      _root_.deriv (qvec P δ (2 * P.K * r) k) θ = 4 * π := by
  have h := I.prof.pdq (-1) le_rfl
  rw [neg_neg, I.v0_eq, ← I.funH_v0c, I.dq_eq, re_inner_Hd, real_inner_comm] at h
  have h2 := inner_funH_funH' (P := P) (smoothPer_dqvec δ (2 * P.K * r)) I.v0c_smooth I.v0c_mean
  rw [h, mul_one] at h2
  rw [h2]
  refine (Finset.sum_congr rfl fun k _ => ?_)
  congr 1; congr 1; funext θ; ring

end LinearInputsFor

/-- `∑λ ∫ v₀ ∂U = -κ ∑λ ∫ w' U` when `v₀' = κ w'`. -/
lemma sum_ibp {δ r : ℝ} {hr : SelfCons P δ r} {V : V0Data P δ r} (I : LinearInputsFor P δ r hr V) (g : ℝ → ℝ) (κ : ℝ)
    (hκ : ∀ k θ, _root_.deriv (I.v0c k) θ = κ * g θ) {U : Idx P.d → ℝ → ℝ} (hU : SmoothPer P U) :
    ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), I.v0c k θ * _root_.deriv (U k) θ =
      -κ * ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), g θ * U k θ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := SPer.integral_deriv_mul (I.v0c_smooth k) (hU k)
  simp only [hκ] at h
  have e : ∫ θ in (0 : ℝ)..(2 * π), κ * g θ * U k θ = κ * ∫ θ in (0 : ℝ)..(2 * π), g θ * U k θ := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring
  rw [e] at h
  have : ∫ θ in (0 : ℝ)..(2 * π), I.v0c k θ * _root_.deriv (U k) θ =
      -(κ * ∫ θ in (0 : ℝ)..(2 * π), g θ * U k θ) := by linarith
  rw [this]; ring

/-- **`P0Explicit` from the one-dimensionality of `ker A*`.** -/
theorem p0Explicit_of_ker {r₀ : ℝ} {hr : SelfCons P 0 r₀} {V : V0Data P 0 r₀} (I : LinearInputsFor P 0 r₀ hr V)
    (hker : Ladj0Ker1 P r₀) : P0Explicit I.toLinearInputs r₀ := by
  intro U hU
  obtain ⟨κ, hκ⟩ := hker I.v0c I.v0c_smooth I.Ladj_v0c
  have hq : ∀ k, qvec P 0 (2 * P.K * r₀) k = q0LP P.K r₀ := fun k => by
    funext θ; exact q_zero_eq_q0LP _ _ _ _
  have h1 := I.pCLM_funH (W := fun k => _root_.deriv (U k)) (fun k => (hU k).deriv)
    (fun k => (hU k).integral_deriv)
  have h2 := I.pairing_dq
  simp only [hq] at h2
  have h3 := sum_ibp I (wder P.K r₀) κ hκ (U := fun _ => q0LP P.K r₀) (fun _ => sper_q0LP _ _)
  rw [h2] at h3
  have hZ := Zvm_pos (2 * P.K * r₀)
  set Z := Zvm (2 * P.K * r₀)
  have hint : ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), wder P.K r₀ θ * q0LP P.K r₀ θ =
      1 - 2 * π * (2 * π / Z ^ 2) := by
    have e : ∀ θ, wder P.K r₀ θ * q0LP P.K r₀ θ = q0LP P.K r₀ θ - 2 * π / Z ^ 2 := fun θ => by
      have := (q0LP_pos P.K r₀ θ).ne'
      have hZ' : Zvm (2 * P.K * r₀) = Z := rfl
      unfold wder; rw [hZ']; field_simp
    simp_rw [e]
    rw [intervalIntegral.integral_sub ((continuous_q0LP _ _).intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_const]
    have hn : ∫ θ in (0 : ℝ)..(2 * π), q0LP P.K r₀ θ = 1 := by
      have := q_integral 0 (P.ω ⟨0, by simp⟩) (2 * P.K * r₀)
      simpa [q_zero_eq_q0LP] using this
    rw [hn, ← Finset.sum_mul, P.sum_lam]
    ring
  rw [hint] at h3
  have hne : Z ^ 2 - 4 * π ^ 2 ≠ 0 := by
    intro h
    have : 1 - 2 * π * (2 * π / Z ^ 2) = 0 := by field_simp; linarith
    rw [this] at h3; nlinarith [Real.pi_pos]
  have hk : -κ * (Z ^ 2 - 4 * π ^ 2) = 4 * π * Z ^ 2 := by
    have : 4 * π = -κ * (1 - 2 * π * (2 * π / Z ^ 2)) := h3
    field_simp at this ⊢
    linarith
  have hsum := sum_ibp I (wder P.K r₀) κ hκ hU
  refine h1.trans ?_
  have key : (4 * π)⁻¹ * (-κ) = Z ^ 2 / (Z ^ 2 - 4 * π ^ 2) := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    linarith [hk]
  rw [hsum, ← mul_assoc, key]
  rfl

end Kuramoto
