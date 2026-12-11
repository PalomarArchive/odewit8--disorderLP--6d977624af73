module

public import KuramotoLean.T1.SpectrumEnergyDensity
public import KuramotoLean.T1.SpectrumScalarGap
public import KuramotoLean.T1.SpectrumNeutral

/-! # T1-4: coercivity of the vector Dirichlet form modulo the common rotation mode -/

@[expose] public section

noncomputable section

open MeasureTheory Real intervalIntegral

namespace Kuramoto.SpecEnergy

variable (P : Params) {r : ℝ} {u : Idx P.d → ℝ → ℝ}

/-- The residual after subtracting the weighted L² projection onto the common rotation mode. -/
def angularResidual (r : ℝ) (u : Idx P.d → ℝ → ℝ) (k : Idx P.d) (θ : ℝ) : ℝ :=
  u k θ - (2 * P.K * momS P u) * (q0LP P.K r θ * sin θ)

lemma smoothPer_angularResidual (r : ℝ) (hu : SmoothPer P u) :
    SmoothPer P (angularResidual P r u) :=
  fun k => (hu k).sub (((sper_q0LP P.K r).mul SpecKer.sper_sin).const_mul _)

lemma angularResidual_mean (hK : 0 < P.K) (hr : 0 < r) (hu : SmoothPer P u)
    (hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) (k : Idx P.d) :
    ∫ θ in (0 : ℝ)..(2 * π), angularResidual P r u k θ = 0 := by
  unfold angularResidual
  rw [intervalIntegral.integral_sub (f := u k) (g := fun θ => (2 * P.K * momS P u) * (q0LP P.K r θ * sin θ))
    ((hu k).cont.intervalIntegrable _ _)
    ((continuous_const.mul ((continuous_q0LP _ _).mul continuous_sin)).intervalIntegrable _ _),
    hm, intervalIntegral.integral_const_mul, SpecKer.int_q_sin (by positivity)]
  ring

private lemma integral_residual_sq (hK : 0 < P.K) (hr : 0 < r) (hfix : r = Ψ (2 * P.K * r))
    (hu : ∀ k, Continuous (u k)) (k : Idx P.d) :
    (∫ θ in (0 : ℝ)..(2 * π), angularResidual P r u k θ ^ 2 / q0LP P.K r θ) =
      (∫ θ in (0 : ℝ)..(2 * π), u k θ ^ 2 / q0LP P.K r θ) -
      2 * (2 * P.K * momS P u) * (∫ θ in (0 : ℝ)..(2 * π), sin θ * u k θ) +
      (2 * P.K * momS P u) ^ 2 / (2 * P.K) := by
  let d := 2 * P.K * momS P u
  have he θ : angularResidual P r u k θ ^ 2 / q0LP P.K r θ =
      1 * (u k θ ^ 2 / q0LP P.K r θ) + (-2*d) * (sin θ * u k θ) +
        d^2 * (q0LP P.K r θ * (sin θ * sin θ)) := by
    unfold angularResidual
    change (u k θ - d * _) ^ 2 / _ = _
    field_simp [(q0LP_pos P.K r θ).ne']; ring
  simp_rw [he]
  rw [SpecKer.int3 (g1 := fun θ => u k θ ^ 2 / q0LP P.K r θ)
    (g2 := fun θ => sin θ * u k θ) (g3 := fun θ => q0LP P.K r θ * (sin θ * sin θ))
    (((hu k).pow 2).div (continuous_q0LP _ _) fun θ => (q0LP_pos _ _ θ).ne')
    (continuous_sin.mul (hu k)) ((continuous_q0LP _ _).mul (continuous_sin.mul continuous_sin))]
  have hi : (∫ θ in (0 : ℝ)..(2 * π), q0LP P.K r θ * (sin θ * sin θ)) = 1 / (2 * P.K) := by
    apply mul_left_cancel₀ (a := 2 * P.K * r) (by positivity)
    rw [SpecKer.int_q_sin_sq hfix]
    field_simp
  rw [hi]
  dsimp [d]
  ring

/-- BGP's positive scalar stability constant controls the vector residual about its
common neutral mode. The variance about the class average is damped with coefficient ½. -/
theorem Dfun_angularResidual_le (hK : 0 < P.K) (hr : 0 < r) (hfix : r = Ψ (2 * P.K * r))
    (hu : ∀ k, Continuous (u k)) (hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    (1 - P.K * (1-r^2)) * (∑ k, P.lam k *
      ∫ θ in (0 : ℝ)..(2 * π), angularResidual P r u k θ ^ 2 / q0LP P.K r θ) ≤ Dfun P r u := by
  let E := ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), u k θ ^ 2 / q0LP P.K r θ
  let Eav := ∫ θ in (0 : ℝ)..(2 * π), classAverage P u θ ^ 2 / q0LP P.K r θ
  have hD : Dfun P r u = 1/2 * E - P.K * (momC P u ^ 2 + momS P u ^ 2) := by
    simp only [Dfun, E, Wf, div_eq_mul_inv, one_mul, pow_two]
  have hc : (∫ θ in (0 : ℝ)..(2 * π), cos θ * classAverage P u θ) = momC P u :=
    integral_mul_classAverage P continuous_cos hu
  have hs : (∫ θ in (0 : ℝ)..(2 * π), sin θ * classAverage P u θ) = momS P u :=
    integral_mul_classAverage P continuous_sin hu
  have h0 : ∫ θ in (0 : ℝ)..(2 * π), classAverage P u θ = 0 := by
    simpa [hm] using integral_mul_classAverage P (f := fun _ => 1) continuous_const hu
  have hst := SpecKer.dirichlet_stable hK hr hfix (continuous_classAverage P hu) h0
  rw [hc, hs] at hst
  change (1-P.K*(1-r^2))*(Eav-2*P.K*momS P u^2) ≤ 1/2*Eav-P.K*(momC P u^2+momS P u^2) at hst
  have hav := dirichlet_classAverage_le P r hu
  rw [hc, hs, hD] at hav
  change 1/2*Eav-P.K*(momC P u^2+momS P u^2) ≤ 1/2*E-P.K*(momC P u^2+momS P u^2) at hav
  have hvar : 0 ≤ E - Eav := by linarith
  have hc' := SpecBessel.half_lt_K_one_sub hK hr hfix
  have hrem := mul_nonneg (show 0 ≤ 1/2 - (1-P.K*(1-r^2)) by linarith) hvar
  have hres : (∑ k, P.lam k *
      ∫ θ in (0 : ℝ)..(2 * π), angularResidual P r u k θ ^ 2 / q0LP P.K r θ) =
      E - 2*P.K*momS P u ^ 2 := by
    simp_rw [integral_residual_sq P hK hr hfix hu, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, P.sum_lam, one_mul]
    have he (k : Idx P.d) : P.lam k * (2 * (2 * P.K * momS P u) *
        (∫ θ in (0 : ℝ)..(2 * π), sin θ * u k θ)) =
        2 * (2 * P.K * momS P u) * (P.lam k * ∫ θ in (0 : ℝ)..(2 * π), sin θ * u k θ) := by ring
    simp_rw [he, ← Finset.mul_sum]
    change E - _ * momS P u + _ = _
    field_simp; ring
  rw [hres, hD]
  linarith only [hst, hrem]

/-- The angular residual is obtained by subtracting a multiple of the translation derivative. -/
lemma funH_angularResidual (hr : 0 < r) (s : ℝ) (hu : SmoothPer P u) :
    funH P s (angularResidual P r u) (smoothPer_angularResidual P r hu) =
      funH P s u hu - (-(momS P u) / r) • funH P s (dqfun P 0 r) (smoothPer_dqvec 0 _) := by
  let c := -(momS P u) / r
  have he : angularResidual P r u = fun k θ => u k θ - c * dqfun P 0 r k θ := by
    funext k θ
    have hq : qvec P 0 (2 * P.K * r) k = q0LP P.K r := funext (qv0_apply k)
    unfold angularResidual dqfun
    rw [hq, SpecKer.deriv_q0]
    dsimp [c]
    field_simp [hr.ne']
  have hd : SmoothPer P (dqfun P 0 r) := smoothPer_dqvec 0 _
  rw [funH_congr s he _ (fun k => (hu k).sub ((hd k).const_mul c)),
    funH_sub hu (fun k => (hd k).const_mul c), funH_smul hd c s]
  exact congrArg (fun y => funH P s u hu - y) (Complex.coe_smul c (funH P s (dqfun P 0 r) hd))

/-- Classwise Poincaré comparison in the BGP pairing, with the Haar normalization
included in the positive constant. -/
theorem Dfun_angularResidual_BGP_le (hK : 0 < P.K) (hr : 0 < r) (hfix : r = Ψ (2 * P.K * r))
    (hu : SmoothPer P u) (hm : ∀ k, ∫ θ in (0 : ℝ)..(2 * π), u k θ = 0) :
    let w := funH P (-1) (angularResidual P r u) (smoothPer_angularResidual P r hu)
    ((1 - P.K * (1-r^2)) / poincareConst P.K r) * formBGP P.K r w w ≤ Dfun P r u := by
  dsimp only
  rw [formBGP_funH]
  let g := 1 - P.K * (1-r^2)
  let C := poincareConst P.K r
  let v := angularResidual P r u
  let hv := smoothPer_angularResidual P r hu
  have hc : 0 < C := poincareConst_pos P.K r
  have hg : 0 < g := sub_pos.mpr (SpecKer.K_one_sub_lt hK hr hfix)
  have he : (∑ k, P.lam k * QB P.K r (funL2 (-1) (hv k)) (funL2 (-1) (hv k))) ≤
      C * ∑ k, P.lam k * ∫ θ in (0 : ℝ)..(2 * π), v k θ ^ 2 / q0LP P.K r θ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (QB_funL2_le P.K r (hv k) (angularResidual_mean P hK hr hu hm k))
      (P.lam_pos k).le
  have hh := mul_le_mul_of_nonneg_left he (div_nonneg hg.le hc.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at hh
  exact hh.trans (Dfun_angularResidual_le P hK hr hfix (fun k => (hu k).cont) hm)

/-- A strictly positive spectral gap on the complement of the BGP neutral mode.
The Dirichlet form is evaluated on level one and the projection on level minus one. -/
theorem Dh_transverse_gap_stBranch (P : Params) (hK : 1 < P.K) :
    let r := (stBranch P hK).r₀
    ∃ c : ℝ, 0 < c ∧ ∀ v : Hd P,
      let w := transverse P r (inclH P 1 (-1) (by norm_num) v)
      c * formBGP P.K r w w ≤ Dh P r v := by
  let r := (stBranch P hK).r₀
  let c := (1 - P.K * (1-r^2)) / poincareConst P.K r
  let W := fun v : Hd P => transverse P r (inclH P 1 (-1) (by norm_num) v)
  obtain ⟨hδ, hr, hfix, h0, hsc, _⟩ := stBranch_spec P hK
  have hK0 : 0 < P.K := by linarith
  have hs := hsc 0 ⟨by linarith, hδ⟩
  rw [h0] at hs
  have hc : 0 < c := div_pos (sub_pos.mpr (SpecKer.K_one_sub_lt hK0 hr hfix)) (poincareConst_pos _ _)
  refine ⟨c, hc, fun v => ?_⟩
  have hw : Continuous W := (continuous_transverse P r).comp (inclH P 1 (-1) (by norm_num)).continuous
  have hleft : Continuous (fun x => c * formBGP P.K r (W x) (W x)) :=
    continuous_const.mul ((formBGPCLM P.K r).continuous₂.comp (hw.prodMk hw))
  apply (dense_funH_mean_zero P 1).induction (P := fun x => c * formBGP P.K r (W x) (W x) ≤ Dh P r x)
    _ (isClosed_le hleft (continuous_Dh P r)) v
  rintro _ ⟨u, hu, hm, rfl⟩
  have hgap := Dfun_angularResidual_BGP_le P hK0 hr hfix hu hm
  dsimp only at hgap
  rw [funH_angularResidual P hr (-1) hu] at hgap
  have hmin := formBGP_transverse_le P r (funH P (-1) u hu) (-(momS P u) / r)
  dsimp only [W]
  rw [funH_incl, Dh_funH hs.momC_qvec hu hm]
  exact (mul_le_mul_of_nonneg_left hmin hc.le).trans hgap

end Kuramoto.SpecEnergy
