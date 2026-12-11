module

public import KuramotoLean.T1.SpectrumEnergy
public import KuramotoLean.MainTheorem

/-! # T1-4: the explicit zero-disorder left neutral mode

The primitive of the derivative in Appendix E gives a periodic left eigenfunction
in every class. Its pairing with the tangent is strictly negative on the synchronized branch.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory intervalIntegral

namespace Kuramoto.SpecEnergy

lemma wder_eq_Wf (K r : ℝ) :
    wder K r = fun x => 1 - (2 * π / Zvm (2 * K * r) ^ 2) * Wf K r x := by
  funext x
  unfold wder Wf
  ring

lemma sper_wder (K r : ℝ) : SPer (wder K r) := by
  rw [wder_eq_Wf]
  exact (SPer.const 1).sub ((sper_Wf K r).const_mul _)

lemma integral_wder (K r : ℝ) : ∫ x in (0 : ℝ)..(2 * π), wder K r x = 0 := by
  rw [wder_eq_Wf, intervalIntegral.integral_sub (f := fun _ => 1) (g := fun x => (2 * π / Zvm (2 * K * r) ^ 2) * Wf K r x) (by simp)
      ((continuous_const.mul (sper_Wf K r).cont).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have hw : (∫ x in (0 : ℝ)..(2 * π), Wf K r x) = Zvm (2 * K * r) ^ 2 := by
    simpa only [Wf, one_div] using (SpecKer.int_inv_q (K := K) (r := r))
  rw [hw]
  simp only [sub_zero, smul_eq_mul, mul_one]
  field_simp [(Zvm_pos (2 * K * r)).ne']
  ring

lemma wder_mul_q (K r x : ℝ) :
    wder K r x * q0LP K r x = q0LP K r x - 2 * π / Zvm (2 * K * r) ^ 2 := by
  unfold wder
  field_simp [(q0LP_pos K r x).ne']

private lemma Jc_sub_const (K : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (c x : ℝ) :
    Jc K (fun θ => q θ - c) x = Jc K q x := by
  have hm {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∫ θ in (0 : ℝ)..(2 * π), g θ = 0) :
      ∫ θ in (0 : ℝ)..(2 * π), g θ * (q θ - c) = ∫ θ in (0 : ℝ)..(2 * π), g θ * q θ := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (f := fun θ => g θ * q θ) (g := fun θ => g θ * c)
      ((hg.mul hq).intervalIntegrable _ _) ((hg.mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, h0, zero_mul, sub_zero]
  rw [Jc_eq K (v := fun θ => q θ - c) (hq.sub continuous_const), Jc_eq K hq, hm continuous_cos (by simp),
    hm continuous_sin (by simp)]

/-- The raw zero-disorder eigenfunction solves the formal adjoint equation exactly. -/
theorem Ladj_prim_wder (P : Params) (r : ℝ) (hr : momC P (qv0 P r) = r)
    (k : Idx P.d) (θ : ℝ) :
    Ladj P 0 (qv0 P r) (fun _ => prim (wder P.K r)) k θ = 0 := by
  let c := 2 * π / Zvm (2 * P.K * r) ^ 2
  have hd := deriv_prim (sper_wder P.K r).cont
  have hsum : (fun t => ∑ i, P.lam i * (qv0 P r i t * wder P.K r t)) =
      fun t => q0LP P.K r t - c := by
    funext t
    simp only [qv0_apply, mul_comm (q0LP _ _ t), wder_mul_q, ← Finset.sum_mul, P.sum_lam, one_mul, c]
  have hJ : Jc P.K (q0LP P.K r) θ = Jstar P (qv0 P r) θ := by
    have hq : ∀ i, qv0 P r i = q0LP P.K r := fun i => funext (qv0_apply i)
    simp only [Jstar, hq, ← Finset.sum_mul, P.sum_lam, one_mul]
  have hdd : _root_.deriv (wder P.K r) θ = -c * (2 * P.K * r * sin θ * Wf P.K r θ) := by
    rw [wder_eq_Wf]
    have h := (hasDerivAt_const θ (1 : ℝ)).fun_sub (((sper_Wf P.K r).hasDerivAt θ).const_mul c)
    rw [h.deriv, deriv_Wf]; ring
  unfold Ladj
  dsimp only
  rw [hd, hsum, Jc_sub_const P.K (continuous_q0LP P.K r), hJ, Jstar_qv0 hr, hdd, wder_eq_Wf]
  dsimp only [c]
  ring

/-- The pairing with the tangent is nonzero whenever the stationary profile is nonconstant. -/
theorem pairing_prim_wder (P : Params) (r : ℝ) :
    (∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), prim (wder P.K r) θ * dqfun P 0 r k θ) =
      -(1 - (2 * π / Zvm (2 * P.K * r) ^ 2) * (2 * π)) := by
  have hq : ∀ k, qv0 P r k = q0LP P.K r := fun k => funext (qv0_apply k)
  have he (k : Idx P.d) : dqfun P 0 r k = _root_.deriv (q0LP P.K r) := congrArg _ (hq k)
  simp_rw [he, ← Finset.sum_mul, P.sum_lam, one_mul]
  have h := (sper_prim (sper_wder P.K r) (integral_wder P.K r)).integral_deriv_mul (sper_q0LP P.K r)
  rw [deriv_prim (sper_wder P.K r).cont] at h
  simp_rw [wder_mul_q] at h
  rw [intervalIntegral.integral_sub ((continuous_q0LP P.K r).intervalIntegrable _ _) (by simp),
    intervalIntegral.integral_const, SpecKer.int_q] at h
  simp only [sub_zero, smul_eq_mul] at h
  linarith

/-- Explicit left mode for the synchronized branch at zero disorder. -/
def v0Data_zero (P : Params) (hK : 1 < P.K) : V0Data P 0 (stBranch P hK).r₀ where
  raw := fun _ => prim (wder P.K (stBranch P hK).r₀)
  smooth := fun _ => sper_prim (sper_wder _ _) (integral_wder _ _)
  ker := by
    obtain ⟨hδ, _, _, h0, hs, _⟩ := stBranch_spec P hK
    have h := hs 0 ⟨by linarith, hδ⟩
    rw [h0] at h
    exact ⟨fun _ => 0, Ladj_prim_wder P _ h.momC_qvec⟩
  pair_ne := by
    rw [pairing_prim_wder]
    have hr := (stBranch_spec P hK).2.1
    have hx : 2 * P.K * (stBranch P hK).r₀ ≠ 0 := by positivity
    have hZ := Zvm_gt _ hx
    have hZpos := Zvm_pos (2 * P.K * (stBranch P hK).r₀)
    intro he
    field_simp at he
    nlinarith [sq_lt_sq' ((neg_lt_zero.mpr hZpos).trans (by positivity)) hZ]

end Kuramoto.SpecEnergy
