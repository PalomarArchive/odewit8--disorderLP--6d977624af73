module

public import KuramotoLean.T1.SpectrumLeftMode
public import KuramotoLean.T1.SpectrumNeutral
public import KuramotoLean.T1.SpectrumEnergyDensity
public import KuramotoLean.T1.SpectrumBranch

/-! # T1-4: identification of the spectral and BGP projections at zero disorder -/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto.SpecEnergy

private lemma bp_dq_mul_Wf (K r θ : ℝ) :
    bp K r (_root_.deriv (q0LP K r)) θ * Wf K r θ = wder K r θ := by
  let c := 2 * π / Zvm (2 * K * r) ^ 2
  have hw (t : ℝ) : (q0LP K r t - c) * Wf K r t = wder K r t := by
    rw [sub_mul, q_mul_Wf, wder_eq_Wf]
  have hi : ∫ t in (0 : ℝ)..(2 * π), (q0LP K r t - c) * Wf K r t = 0 := by
    simpa only [hw] using integral_wder K r
  have h := eq_bp K r (sper_q0LP K r).deriv (sper_q0LP K r).integral_deriv
    (H := fun t => q0LP K r t - c) (fun t => ((sper_q0LP K r).hasDerivAt t).sub_const c) hi
  rw [← h, hw]

private lemma integral_kernel_mul (K r κ : ℝ) {v u : ℝ → ℝ} (hv : SPer v) (hu : SPer u)
    (hu0 : ∫ θ in (0 : ℝ)..(2 * π), u θ = 0)
    (hk : ∀ t, _root_.deriv v t = κ * wder K r t) :
    ∫ θ in (0 : ℝ)..(2 * π), v θ * u θ =
      -(κ * (2 * π)) * QB K r (funL2 (-1) hu) (funL2 (-1) (sper_q0LP K r).deriv) := by
  have hb := hv.integral_deriv_mul (sper_bp K r hu hu0)
  rw [deriv_bp K r hu hu0] at hb
  have hp (θ : ℝ) : _root_.deriv v θ * bp K r u θ =
      κ * (bp K r u θ * bp K r (_root_.deriv (q0LP K r)) θ * Wf K r θ) := by
    rw [hk, ← bp_dq_mul_Wf]; ring
  simp_rw [hp] at hb
  rw [intervalIntegral.integral_const_mul] at hb
  rw [QB_funL2 K r hu (sper_q0LP K r).deriv hu0 (sper_q0LP K r).integral_deriv,
    ← bp_mul_form K r hu (sper_q0LP K r).deriv hu0 (sper_q0LP K r).integral_deriv]
  field_simp
  linarith

/-- At level minus one the profile projection agrees with BGP-orthogonal projection,
for every admissible normalization of the zero-disorder left eigenvector. -/
theorem Ps_zero_eq_transverse (P : Params) (hK : 1 < P.K)
    (V : V0Data P 0 (stBranch P hK).r₀) (x : Hd P) :
    V.prof.Ps (-1) 0 x = transverse P (stBranch P hK).r₀ x := by
  let r := (stBranch P hK).r₀
  let e := neutralMode P r (-1)
  let p := V.prof.pCLM (-1) 0
  obtain ⟨κ, hκ⟩ := ker0_stBranch P hK _ V.v0fun_smooth V.v0fun_ker
  have hdq (k) : dqfun P 0 r k = _root_.deriv (q0LP P.K r) := by
    change _root_.deriv (qv0 P r k) = _
    rw [show qv0 P r k = q0LP P.K r from funext (qv0_apply k)]
  have heq (k) : funL2 (-1) (smoothPer_dqvec (P := P) 0 (2 * P.K * r) k) =
        funL2 (-1) (sper_q0LP P.K r).deriv := by
    have hc : ∀ (f g : ℝ → ℝ) (hf : SPer f) (hg : SPer g), f = g →
        funL2 (-1) hf = funL2 (-1) hg := by rintro f _ hf _ rfl; rfl
    exact hc _ _ _ _ (hdq k)
  have he (y : Hd P) : 4 * π * p y = -(κ * (2 * π)) * formBGP P.K r y e := by
    apply (dense_funH_mean_zero P (-1)).induction (P := fun z =>
      4 * π * p z = -(κ * (2 * π)) * formBGP P.K r z e) _
      (isClosed_eq (continuous_const.mul p.continuous)
        (continuous_const.mul ((formBGPCLM P.K r).flip e).continuous)) y
    rintro _ ⟨u, hu, hm, rfl⟩
    have hleft : p (funH P (-1) u hu) = inner ℝ (funH P (-(-1)) V.v0fun V.v0fun_smooth)
        (funH P (-1) u hu) := by
      change V.prof.pCLM (-1) 0 _ = _
      rw [ProfileData.pCLM_apply, rotH_zero, ContinuousLinearMap.id_apply, re_inner_Hd]
      rfl
    rw [hleft, inner_funH_funH_lvl _ _ _ hm]
    change _ = _ * formBGP P.K r (funH P (-1) u hu) (funH P (-1) (dqfun P 0 r) _)
    unfold dqfun
    rw [formBGP_funH P.K r hu (smoothPer_dqvec (P := P) 0 (2 * P.K * r)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_kernel_mul P.K r κ (V.v0fun_smooth k) (hu k) (hm k) (hκ k), heq]
    ring
  have hpe : p e = 1 := by
    have h := V.prof.pCLM_dq (s := -1) le_rfl 0
    rw [rotH_zero, ContinuousLinearMap.id_apply] at h
    exact h
  have hnorm := he e
  rw [hpe, mul_one] at hnorm
  have hn : formBGP P.K r e e ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hnorm; linarith [Real.pi_pos]
  have hpx : p x = formBGP P.K r x e / formBGP P.K r e e := by
    apply (eq_div_iff hn).2
    have hα : -(κ * (2 * π)) ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hnorm; linarith [Real.pi_pos]
    apply mul_left_cancel₀ hα
    calc
      -(κ * (2 * π)) * (p x * formBGP P.K r e e) =
        (-(κ * (2 * π)) * formBGP P.K r e e) * p x := by ring
      _ = _ := by rw [← hnorm]; exact he x
  change x - p x • rotH P 0 (V.prof.dq (-1)) = x - _ • e
  rw [rotH_zero, ContinuousLinearMap.id_apply, hpx]
  rfl

end Kuramoto.SpecEnergy
